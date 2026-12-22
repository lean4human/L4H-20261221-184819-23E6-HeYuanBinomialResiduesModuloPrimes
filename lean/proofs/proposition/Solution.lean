import Target

/-!
Finite residue classification for binomial coefficients modulo a prime.

Lucas's theorem reads `choose (a * n) (b * n) % p` digit by digit in base `p`
through a deterministic machine whose states are a carry below `a`, a carry
below `b`, a residue below `p` and a flag recording a nonzero digit. A shortest
digit word reaching a given state visits distinct states, so it has fewer than
`2 * a * b * p` digits and its number is below `p ^ (2 * a * b * p)`.

Argument and Lean proof by loning (CC BY 4.0), first reported in
https://github.com/lean4human/L4H-20261214-220221-B2FD-HeYuanBinomialResiduesModuloPrimes/issues/2
-/

theorem BinomialResidues.short_word {State Digit : Type} [Fintype State]
    (step : State → Digit → State) (start : State) (word : List Digit) :
    ∃ short : List Digit, short.length < Fintype.card State ∧
      short.foldl step start = word.foldl step start := by
  let goal := word.foldl step start
  let feasible (n : ℕ) : Prop := ∃ u : List Digit, u.length = n ∧ u.foldl step start = goal
  classical
  have hfeas : ∃ n, feasible n := ⟨word.length, word, rfl, rfl⟩
  obtain ⟨u, hu, hrun⟩ := Nat.find_spec hfeas
  have hcompare (i j : ℕ) (hij : i < j) (hj : j ≤ u.length)
      (heq : (u.take i).foldl step start = (u.take j).foldl step start) : False := by
    let v := u.take i ++ u.drop j
    have hlen : v.length < Nat.find hfeas := by
      simp only [v, List.length_append, List.length_take, List.length_drop]
      omega
    have hstate : v.foldl step start = goal := by
      calc
        _ = (u.drop j).foldl step ((u.take i).foldl step start) := List.foldl_append
        _ = (u.drop j).foldl step ((u.take j).foldl step start) := by rw [heq]
        _ = u.foldl step start := by rw [← List.foldl_append, List.take_append_drop]
        _ = _ := hrun
    exact Nat.find_min hfeas hlen ⟨v, rfl, hstate⟩
  let visit (i : Fin (u.length + 1)) : State := (u.take i).foldl step start
  have hinj : Function.Injective visit := by
    intro i j hij
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hl | he | hr
    · exact (hcompare i j hl (by omega) hij).elim
    · exact he
    · exact (hcompare j i hr (by omega) hij.symm).elim
  have hcard := Fintype.card_le_of_injective visit hinj
  rw [Fintype.card_fin] at hcard
  exact ⟨u, by omega, hrun⟩

abbrev BinomialResidues.State (a b p : ℕ) := Fin a × Fin b × Fin p × Bool

def BinomialResidues.carry {a p : ℕ} (u : Fin a) (d : Fin p) : Fin a :=
  ⟨(u.val + a * d.val) / p, by
    have hp : 0 < p := d.pos
    have hu : u.val < a := u.isLt
    have hd : d.val + 1 ≤ p := d.isLt
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    calc
      _ < a * (d.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ a * p := Nat.mul_le_mul_left _ hd⟩

def BinomialResidues.step {a b p : ℕ} (s : BinomialResidues.State a b p) (d : Fin p) :
    BinomialResidues.State a b p :=
  let x := (s.1.val + a * d.val) % p
  let y := (s.2.1.val + b * d.val) % p
  (BinomialResidues.carry s.1 d, BinomialResidues.carry s.2.1 d,
    ⟨(s.2.2.1.val * x.choose y) % p, Nat.mod_lt _ d.pos⟩,
    s.2.2.2 || decide (d.val ≠ 0))

def BinomialResidues.number {p : ℕ} : List (Fin p) → ℕ
  | [] => 0
  | d :: ds => d.val + p * BinomialResidues.number ds

theorem BinomialResidues.number_lt_pow {p : ℕ} (digits : List (Fin p)) :
    BinomialResidues.number digits < p ^ digits.length := by
  induction digits with
  | nil => simp [BinomialResidues.number]
  | cons d ds ih =>
    simp only [BinomialResidues.number, List.length_cons]
    have hnext := Nat.mul_le_mul_left p
      (show BinomialResidues.number ds + 1 ≤ p ^ ds.length by omega)
    rw [Nat.mul_add, Nat.mul_one] at hnext
    rw [pow_succ, mul_comm _ p]
    have hd := d.isLt
    omega

theorem BinomialResidues.exists_digits (p : ℕ) (hp : 1 < p) (n : ℕ) :
    ∃ digits : List (Fin p), BinomialResidues.number digits = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact ⟨[], hn.symm⟩
    obtain ⟨ds, hds⟩ := ih (n / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp)
    exact ⟨⟨n % p, Nat.mod_lt _ (by omega)⟩ :: ds, by
      simp only [BinomialResidues.number, hds]
      exact Nat.mod_add_div n p⟩

def BinomialResidues.value {a b p : ℕ} (s : BinomialResidues.State a b p) (n : ℕ) : ℕ :=
  (s.2.2.1.val * (s.1.val + a * n).choose (s.2.1.val + b * n)) % p

theorem BinomialResidues.transition_value {a b p : ℕ} [Fact (Nat.Prime p)]
    (s : BinomialResidues.State a b p) (d : Fin p) (n : ℕ) :
    BinomialResidues.value s (d.val + p * n) =
      BinomialResidues.value (BinomialResidues.step s d) n := by
  let x := s.1.val + a * d.val
  let y := s.2.1.val + b * d.val
  have hx : s.1.val + a * (d.val + p * n) = x + p * (a * n) := by dsimp [x]; ring
  have hy : s.2.1.val + b * (d.val + p * n) = y + p * (b * n) := by dsimp [y]; ring
  have horiginal := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := x + p * (a * n)) (k := y + p * (b * n))
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ d.pos, Nat.add_mul_div_left _ _ d.pos] at horiginal
  simp only [BinomialResidues.value, hx, hy, BinomialResidues.step, BinomialResidues.carry]
  change s.2.2.1.val * (x + p * (a * n)).choose (y + p * (b * n)) % p =
    ((s.2.2.1.val * (x % p).choose (y % p)) % p *
      (x / p + a * n).choose (y / p + b * n)) % p
  rw [Nat.mod_mul_mod]
  simpa only [Nat.ModEq, mul_assoc] using horiginal.mul_left s.2.2.1.val

theorem BinomialResidues.read_word {a b p : ℕ} [Fact (Nat.Prime p)]
    (s : BinomialResidues.State a b p) (digits : List (Fin p)) :
    BinomialResidues.value s (BinomialResidues.number digits) =
      BinomialResidues.value (digits.foldl BinomialResidues.step s) 0 := by
  induction digits generalizing s with
  | nil => rfl
  | cons d ds ih =>
    exact (BinomialResidues.transition_value s d (BinomialResidues.number ds)).trans
      (ih (BinomialResidues.step s d))

theorem BinomialResidues.read_positive {a b p : ℕ} (hp : 0 < p)
    (s : BinomialResidues.State a b p) (digits : List (Fin p)) :
    (digits.foldl BinomialResidues.step s).2.2.2 = true ↔
      s.2.2.2 = true ∨ 0 < BinomialResidues.number digits := by
  induction digits generalizing s with
  | nil => simp [BinomialResidues.number]
  | cons d ds ih =>
    rw [List.foldl_cons, ih]
    simp only [BinomialResidues.step, Bool.or_eq_true, decide_eq_true_eq,
      BinomialResidues.number]
    have hmul : 0 < p * BinomialResidues.number ds ↔ 0 < BinomialResidues.number ds :=
      Nat.mul_pos_iff_of_pos_left hp
    rw [Nat.add_pos_iff_pos_or_pos, hmul]
    simp only [Nat.pos_iff_ne_zero, or_assoc]

theorem BinomialResidues.finite_residue_classification (a b p : ℕ) (hb : 0 < b)
    (hba : b < a) (hp : Nat.Prime p) (r : ℕ) :
    (∃ n : ℕ, 0 < n ∧ Nat.choose (a * n) (b * n) % p = r) ↔
      (∃ m : ℕ, 0 < m ∧ m < p ^ (2 * a * b * p) ∧
        Nat.choose (a * m) (b * m) % p = r) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let start : BinomialResidues.State a b p :=
    (⟨0, by omega⟩, ⟨0, hb⟩, ⟨1, hp.one_lt⟩, false)
  have hinitial (n : ℕ) :
      BinomialResidues.value start n = Nat.choose (a * n) (b * n) % p := by
    simp [start, BinomialResidues.value]
  constructor
  · rintro ⟨n, hn, hr⟩
    obtain ⟨digits, hd⟩ := BinomialResidues.exists_digits p hp.one_lt n
    obtain ⟨short, hlen, hsame⟩ :=
      BinomialResidues.short_word (BinomialResidues.step (a := a) (b := b) (p := p))
        start digits
    have hcard : Fintype.card (BinomialResidues.State a b p) = 2 * a * b * p := by
      simp only [BinomialResidues.State, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      ring
    have hbnd := (BinomialResidues.number_lt_pow short).trans_le
      (Nat.pow_le_pow_right hp.pos (hlen.trans_eq hcard).le)
    have hpflag : (digits.foldl BinomialResidues.step start).2.2.2 = true :=
      (BinomialResidues.read_positive hp.pos start digits).mpr (Or.inr (hd.symm ▸ hn))
    have hpositive : 0 < BinomialResidues.number short := by
      have hf := (BinomialResidues.read_positive hp.pos start short).mp (hsame.symm ▸ hpflag)
      simpa [start] using hf
    have heq : BinomialResidues.value start (BinomialResidues.number short) =
        BinomialResidues.value start (BinomialResidues.number digits) :=
      (BinomialResidues.read_word start short).trans
        ((congrArg (fun s => BinomialResidues.value s 0) hsame).trans
          (BinomialResidues.read_word start digits).symm)
    rw [hinitial, hd, hinitial, hr] at heq
    exact ⟨BinomialResidues.number short, hpositive, hbnd, heq⟩
  · rintro ⟨m, hm, _, he⟩
    exact ⟨m, hm, he⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro a b p hb hba hp _ r _
  exact BinomialResidues.finite_residue_classification a b p hb hba hp r
