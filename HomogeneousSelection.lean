/-
Licensed under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Mathlib

/-!
# A homogeneous metrizable space with a continuous selection for all nonempty closed sets that is not orderable

Main statements:

* `SelectionPowers.question_14`: there is an infinite homogeneous metrizable space `X` such that the nonempty closed subsets
  of `X` have a continuous selection (for the Vietoris topology), but `X` is not orderable. This is a positive answer to
  Question 14 of V. Gutev and T. Nogura, *Selection problems for hyperspaces* (Open Problems in Topology II, Chapter 17).
* `SelectionPowers.homogeneous_example`: moreover `X` is completely metrizable, has a base of clopen sets, is not strongly
  zero-dimensional (its covering dimension is not zero) and is not homeomorphic to a subspace of an ordered space.
* `SelectionPowers.powers_of_space`: there is a completely metrizable space with a base of clopen sets that is not strongly
  zero-dimensional, such that all nonempty closed subspaces of its countable power have such selections. The space is that of
  https://github.com/m5991/closed-set-selection-positive-dimension; `SelectionPowers.hasSelection_of_closed_power` is the same
  statement about the selections for the space itself.

Part 1 (namespace `SelectionDimension`) is taken from the file `SelectionAndDimension.lean` of that repository: the space, its
complete metrizability and its positive dimension. Part 2 (namespace `SelectionPowers`) is written for this file. The written proof is in
`PROOF.md`.
-/

universe u

open TopologicalSpace Set

/-! ## Definitions

The next three definitions are copied from google-deepmind/formal-conjectures (Apache License 2.0),
`FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean`; the code is unchanged, the comments are left out. -/

def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

def closedFamily (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {s | s.Nonempty ∧ IsClosed s}

/-- Two disjoint closed sets can be separated by a clopen set. For a normal space this means that the
covering dimension is at most zero. -/
def StronglyZeroDimensional (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B → ∃ C, IsClopen C ∧ A ⊆ C ∧ Disjoint C B

/-! # Part 1: the space -/

section

open Topology Ordinal Order Filter Uniformity

namespace SelectionDimension

/-! ## Words and the space -/

section Words

section Words

variable {A : Type*}

/-- the word of the first `k` letters of the sequence `t` -/
def pre (t : ℕ → A) (k : ℕ) : List A := (List.range k).map t

/-- the sequence `c, t 0, t 1, …` -/
def cons (c : A) (t : ℕ → A) : ℕ → A
  | 0 => c
  | k + 1 => t k

/-- the sequence that begins with the word `s` and continues with `t` -/
def app (s : List A) (t : ℕ → A) : ℕ → A := s.foldr cons t

theorem pre_length (t : ℕ → A) (k : ℕ) : (pre t k).length = k := by simp [pre]

theorem pre_succ (t : ℕ → A) (k : ℕ) : pre t (k + 1) = pre t k ++ [t k] := by
  simp [pre, List.range_succ]

theorem pre_add (t : ℕ → A) (m k : ℕ) : pre t (m + k) = pre t m ++ pre (fun n => t (m + n)) k := by
  induction k with
  | zero => simp [pre]
  | succ k ih => rw [← add_assoc, pre_succ, ih, pre_succ, List.append_assoc]

theorem take_pre (t : ℕ → A) {m n : ℕ} (h : m ≤ n) : (pre t n).take m = pre t m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pre_add, List.take_left' (pre_length t m)]

theorem pre_cons (c : A) (t : ℕ → A) (k : ℕ) : pre (cons c t) (k + 1) = c :: pre t k := by
  simp [pre, List.range_succ_eq_map, cons, Function.comp_def]

theorem app_nil (t : ℕ → A) : app [] t = t := rfl

theorem app_cons (c : A) (s : List A) (t : ℕ → A) : app (c :: s) t = cons c (app s t) := rfl

theorem app_append (s s' : List A) (t : ℕ → A) : app (s ++ s') t = app s (app s' t) := by
  simp [app, List.foldr_append]

theorem pre_app (s : List A) (t : ℕ → A) (k : ℕ) : pre (app s t) (s.length + k) = s ++ pre t k := by
  induction s with
  | nil => simp [app_nil]
  | cons c s ih =>
    have h : (c :: s).length + k = (s.length + k) + 1 := by simp only [List.length_cons]; ring
    rw [h, app_cons, pre_cons, ih, List.cons_append]

theorem pre_app_self (s : List A) (t : ℕ → A) : pre (app s t) s.length = s := by
  simpa [pre] using pre_app s t 0

end Words

/-- there is a sequence whose letters are chosen one after another -/
theorem exists_seq {A : Type*} (J : List A → A → Prop) (h : ∀ u, ∃ c, J u c) :
    ∃ z : ℕ → A, ∀ n, J (pre z n) (z n) := by
  choose c hJ using h
  let st : ℕ → List A := fun n => Nat.rec ([] : List A) (fun _ p => p ++ [c p]) n
  have hst : ∀ n, st (n + 1) = st n ++ [c (st n)] := fun n => rfl
  let z : ℕ → A := fun n => c (st n)
  have h1 : ∀ n, pre z n = st n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pre_succ, ih, hst]
  refine ⟨z, fun n => ?_⟩
  rw [h1 n]
  exact hJ _

/-- The space: sequences of countable ordinals. If the letter `g = x i` is a limit ordinal, then it belongs to the set
`L u` of the word `u` before it, the next letter is `g + (i + 1)`, and all later letters have the form
`h + (i + 1)` with a limit ordinal `h`. The topology is the subspace topology of the product, where
the ordinals carry the order topology. -/
def space (L : List Ordinal.{0} → Set Ordinal.{0}) : Set (ℕ → Ordinal.{0}) :=
  {x | (∀ i, x i < ω₁) ∧ ∀ i, IsSuccLimit (x i) →
    x i ∈ L (pre x i) ∧ x (i + 1) = x i + ((i + 1 : ℕ) : Ordinal) ∧
      ∀ j, i < j → ∃ h : Ordinal.{0}, IsSuccLimit h ∧ x j = h + ((i + 1 : ℕ) : Ordinal)}

/-- an ordinary letter: a countable ordinal that is not a limit -/
def Ok (a : Ordinal.{0}) : Prop := a < ω₁ ∧ ¬ IsSuccLimit a

theorem not_limit_add (h : Ordinal.{0}) (n : ℕ) : ¬ IsSuccLimit (h + ((n + 1 : ℕ) : Ordinal)) := by
  have : h + ((n + 1 : ℕ) : Ordinal) = Order.succ (h + (n : Ordinal)) := by
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
  rw [this]
  exact fun hl => absurd hl (Order.not_isSuccLimit_succ _)

theorem ordinary_mem {L : List Ordinal.{0} → Set Ordinal.{0}} {x : ℕ → Ordinal.{0}} (hx : ∀ i, Ok (x i)) :
    x ∈ space L := ⟨fun i => (hx i).1, fun i h => absurd h (hx i).2⟩

theorem succ_lt_omega1 {a : Ordinal.{0}} (ha : a < ω₁) : Order.succ a < ω₁ :=
  (Cardinal.isSuccLimit_omega 1).succ_lt ha

theorem add_nat_lt_omega1 {a : Ordinal.{0}} (ha : a < ω₁) (n : ℕ) : a + (n : Ordinal) < ω₁ := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
    exact succ_lt_omega1 ih

theorem app_lt (s : List Ordinal.{0}) (t : ℕ → Ordinal.{0}) (i : ℕ) (hi : i < s.length) :
    app s t i = s[i] := by
  induction s generalizing i with
  | nil => simp at hi
  | cons c s ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

theorem app_add (s : List Ordinal.{0}) (t : ℕ → Ordinal.{0}) (i : ℕ) : app s t (s.length + i) = t i := by
  induction s with
  | nil => simp [app_nil]
  | cons c s ih =>
    have h : (c :: s).length + i = (s.length + i) + 1 := by simp only [List.length_cons]; ring
    rw [h]
    exact ih

/-- the sequences `s, g, g + (k + 1), t` are points of the space -/
theorem exceptional_mem {L : List Ordinal.{0} → Set Ordinal.{0}} {s : List Ordinal.{0}} (hs : ∀ a ∈ s, Ok a)
    {g : Ordinal.{0}} (hg : g ∈ L s) (hg1 : g < ω₁) {t : ℕ → Ordinal.{0}}
    (h0 : t 0 = g + ((s.length + 1 : ℕ) : Ordinal))
    (ht : ∀ j, t j < ω₁ ∧ ∃ h : Ordinal.{0}, IsSuccLimit h ∧ t j = h + ((s.length + 1 : ℕ) : Ordinal)) :
    app s (cons g t) ∈ space L := by
  have key : ∀ i, i < s.length ∨ i = s.length ∨ ∃ j, i = s.length + (j + 1) := by
    intro i
    rcases lt_trichotomy i s.length with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨i - s.length - 1, by omega⟩)
  have hk : app s (cons g t) s.length = g := app_add s (cons g t) 0
  have hj : ∀ j, app s (cons g t) (s.length + (j + 1)) = t j := fun j => app_add s (cons g t) (j + 1)
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rcases key i with h | rfl | ⟨j, rfl⟩
    · rw [app_lt s _ i h]
      exact (hs _ (List.getElem_mem h)).1
    · rwa [hk]
    · rw [hj]
      exact (ht j).1
  · rcases key i with h | rfl | ⟨j, rfl⟩
    · rw [app_lt s _ i h] at hi
      exact absurd hi (hs _ (List.getElem_mem h)).2
    · refine ⟨?_, ?_, fun j hij => ?_⟩
      · rw [hk, pre_app_self]
        exact hg
      · rw [hk]
        exact (hj 0).trans h0
      · obtain ⟨m, rfl⟩ : ∃ m, j = s.length + (m + 1) := ⟨j - s.length - 1, by omega⟩
        rw [hj]
        exact (ht m).2
    · rw [hj] at hi
      obtain ⟨-, h, -, h2⟩ := ht j
      rw [h2] at hi
      exact absurd hi (not_limit_add h _)

/-- cylinders are contained in small neighbourhoods -/
theorem exists_pre_subset {L : List Ordinal.{0} → Set Ordinal.{0}} {U : Set (space L)} (hU : IsOpen U) {x : space L}
    (hx : x ∈ U) : ∃ n, ∀ y : space L, pre y.1 n = pre x.1 n → y ∈ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨I, u, h1, h2⟩ := isOpen_pi_iff.1 hV x.1 hx
  refine ⟨I.sup id + 1, fun y hy => h2 fun i hi => ?_⟩
  have h3 : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have h4 : y.1 i = x.1 i := by
    have h5 := congrArg (fun l => l[i]?) hy
    simpa [pre, h3] using h5
  rw [h4]
  exact (h1 i hi).2

end Words

/-! ## Pairwise disjoint stationary sets -/

section Stationary

/-- `T` contains, for every function `H` on the countable ordinals, a countable limit ordinal closed under `H`.
(This is stationarity, stated with functions.) -/
def Stat (T : Set Ordinal.{0}) : Prop :=
  ∀ H : Ordinal.{0} → Ordinal.{0}, (∀ a < ω₁, H a < ω₁) →
    ∃ g ∈ T, IsSuccLimit g ∧ g < ω₁ ∧ ∀ a < g, H a < g

theorem countable_Iio {b : Ordinal.{0}} (hb : b < ω₁) : (Iio b).Countable := by
  have := Cardinal.countable_Iio_of_lt_omega_one hb
  exact this

theorem iSup_nat_lt {f : ℕ → Ordinal.{0}} (hf : ∀ n, f n < ω₁) : (⨆ n, f n) < ω₁ :=
  Ordinal.iSup_lt_omega_one hf

/-- a function on the countable ordinals is bounded on every countable set -/
theorem exists_bound {s : Set Ordinal.{0}} (hs : s.Countable) {H : Ordinal.{0} → Ordinal.{0}}
    (hH : ∀ a ∈ s, H a < ω₁) : ∃ b < ω₁, ∀ a ∈ s, H a ≤ b := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, Ordinal.omega_pos 1, by simp⟩
  · obtain ⟨e, he⟩ := hs.exists_eq_range hne
    have h1 : ∀ n, H (e n) < ω₁ := fun n => hH _ (he ▸ mem_range_self n)
    refine ⟨⨆ n, H (e n), iSup_nat_lt h1, fun a ha => ?_⟩
    rw [he] at ha
    obtain ⟨n, rfl⟩ := ha
    exact Ordinal.le_iSup (fun n => H (e n)) n

/-- limit ordinals above `α` closed under `H` exist -/
theorem stat_Ioi {α : Ordinal.{0}} (hα : α < ω₁) : Stat {g | α < g} := by
  intro H hH
  have hb : ∀ b : Ordinal.{0}, ∃ c, b < ω₁ → (c < ω₁ ∧ b < c ∧ ∀ a ≤ b, H a < c) := by
    intro b
    by_cases hb : b < ω₁
    · have h1 : (Iic b).Countable := by
        have := countable_Iio (succ_lt_omega1 hb)
        rwa [Order.Iio_succ] at this
      obtain ⟨c, hc, h2⟩ := exists_bound h1 (H := H) (fun a ha => hH a (lt_of_le_of_lt ha hb))
      refine ⟨Order.succ (max b c), fun _ => ⟨succ_lt_omega1 (max_lt hb hc), ?_, fun a ha => ?_⟩⟩
      · exact lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _)
      · exact lt_of_le_of_lt ((h2 a ha).trans (le_max_right _ _)) (Order.lt_succ _)
    · exact ⟨0, fun h => absurd h hb⟩
  choose N hN using hb
  let q : ℕ → Ordinal.{0} := fun n => Nat.rec α (fun _ b => N b) n
  have hq : ∀ n, q n < ω₁ := by
    intro n
    induction n with
    | zero => exact hα
    | succ n ih => exact (hN _ ih).1
  have hq1 : ∀ n, q n < q (n + 1) := fun n => (hN _ (hq n)).2.1
  have hq2 : ∀ n, ∀ a ≤ q n, H a < q (n + 1) := fun n => (hN _ (hq n)).2.2
  have hle : ∀ n, q n ≤ ⨆ n, q n := fun n => Ordinal.le_iSup q n
  have hlt : ∀ n, q n < ⨆ n, q n := fun n => lt_of_lt_of_le (hq1 n) (hle (n + 1))
  have hbelow : ∀ a < ⨆ n, q n, ∃ n, a < q n := fun a ha => Ordinal.lt_iSup_iff.1 ha
  refine ⟨⨆ n, q n, hlt 0, ?_, iSup_nat_lt hq, fun a ha => ?_⟩
  · refine ⟨?_, ?_⟩
    · intro hmin
      exact absurd (hlt 0) (not_lt.2 (hmin (hlt 0).le))
    · intro a ha
      obtain ⟨n, hn⟩ := hbelow a ha.1
      exact ha.2 hn (hlt n)
  · obtain ⟨n, hn⟩ := hbelow a ha
    exact (hq2 n a hn.le).trans (hlt (n + 1))

/-- a stationary set is not a countable union of sets that are not stationary -/
theorem Stat.exists_of_iUnion {T : ℕ → Set Ordinal.{0}} (h : Stat (⋃ n, T n)) : ∃ n, Stat (T n) := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n, ∃ H : Ordinal.{0} → Ordinal.{0}, (∀ a < ω₁, H a < ω₁) ∧
      ∀ g ∈ T n, IsSuccLimit g → g < ω₁ → ∃ a < g, g ≤ H a := by
    intro n
    have := hcon n
    unfold Stat at this
    push Not at this
    exact this
  choose H hH hT using h1
  obtain ⟨g, hg, hlim, hlt, hcl⟩ := h (fun a => ⨆ n, H n a) (fun a ha => iSup_nat_lt fun n => hH n a ha)
  obtain ⟨n, hn⟩ := mem_iUnion.1 hg
  obtain ⟨a, ha, h2⟩ := hT n g hn hlim hlt
  exact absurd (hcl a ha) (not_lt.2 (h2.trans (Ordinal.le_iSup (fun n => H n a) n)))

theorem Stat.mono {T T' : Set Ordinal.{0}} (h : Stat T) (hT : ∀ g ∈ T, IsSuccLimit g → g < ω₁ → g ∈ T') :
    Stat T' := by
  intro H hH
  obtain ⟨g, hg, h1, h2, h3⟩ := h H hH
  exact ⟨g, hT g hg h1 h2, h1, h2, h3⟩

/-- Ulam: a disjoint family of stationary sets, indexed by the finite words of countable ordinals -/
theorem exists_disjoint_stat : ∃ L : List Ordinal.{0} → Set Ordinal.{0},
    (∀ u v g, g ∈ L u → g ∈ L v → u = v) ∧ ∀ u : List Ordinal.{0}, (∀ a ∈ u, a < ω₁) → Stat (L u) := by
  classical
  have he : ∀ b : Ordinal.{0}, ∃ e : Ordinal.{0} → ℕ, b < ω₁ → InjOn e (Iio b) := by
    intro b
    by_cases hb : b < ω₁
    · obtain ⟨e, he⟩ := Set.countable_iff_exists_injOn.1 (countable_Iio hb)
      exact ⟨e, fun _ => he⟩
    · exact ⟨fun _ => 0, fun h => absurd h hb⟩
  choose e he using he
  let U : ℕ → Ordinal.{0} → Set Ordinal.{0} := fun n α => {b | α < b ∧ b < ω₁ ∧ e b α = n}
  have hU : ∀ α : Ordinal.{0}, ∃ n, α < ω₁ → Stat (U n α) := by
    intro α
    by_cases hα : α < ω₁
    · have h1 : Stat (⋃ n, U n α) :=
        (stat_Ioi hα).mono fun g hg _ hlt => mem_iUnion.2 ⟨e g α, hg, hlt, rfl⟩
      obtain ⟨n, hn⟩ := h1.exists_of_iUnion
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hα⟩
  choose n hn using hU
  have hunc : ∃ m, ¬ {α : Ordinal.{0} | α < ω₁ ∧ n α = m}.Countable := by
    by_contra hcon
    push Not at hcon
    have h1 : (Iio (ω₁ : Ordinal.{0})).Countable := by
      refine (countable_iUnion hcon).mono fun α hα => ?_
      exact mem_iUnion.2 ⟨n α, hα, rfl⟩
    have h2 := Cardinal.mk_le_aleph0_iff.2 (countable_coe_iff.2 h1)
    rw [Ordinal.cardinalMk_Iio, Ordinal.card_omega] at h2
    simp at h2
  obtain ⟨m, hm⟩ := hunc
  have hcard : Cardinal.mk (List (Iio (ω₁ : Ordinal.{0}))) ≤
      Cardinal.mk {α : Ordinal.{0} | α < ω₁ ∧ n α = m} := by
    have : Infinite (Iio (ω₁ : Ordinal.{0})) := by
      refine Set.infinite_coe_iff.2 (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k : Ordinal.{0})) ?_ ?_)
      · exact Nat.cast_injective
      · exact fun k => lt_trans (Ordinal.natCast_lt_omega0 k) (Ordinal.omega0_lt_omega_one)
    rw [Cardinal.mk_list_eq_mk, Ordinal.cardinalMk_Iio, Ordinal.card_omega]
    have h3 := not_le.1 (fun h => hm (countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 h)))
    have h4 := Order.succ_le_of_lt h3
    rw [Cardinal.succ_aleph0] at h4
    simpa using h4
  obtain ⟨j⟩ := hcard
  refine ⟨fun u => {g | ∃ h : ∀ a ∈ u, a < ω₁, g ∈ U m (j (u.pmap (fun a ha => ⟨a, ha⟩) h) : Ordinal.{0})}, ?_, ?_⟩
  · rintro u v g ⟨hu, h1⟩ ⟨hv, h2⟩
    have h3 : (j (u.pmap (fun a ha => ⟨a, ha⟩) hu) : Ordinal.{0}) = j (v.pmap (fun a ha => ⟨a, ha⟩) hv) :=
      he g h1.2.1 h1.1 h2.1 (h1.2.2.trans h2.2.2.symm)
    have h4 := j.injective (Subtype.ext h3)
    have h5 := congrArg (List.map Subtype.val) h4
    simpa [List.map_pmap] using h5
  · intro u hu
    have h1 := (j (u.pmap (fun a ha => ⟨a, ha⟩) hu)).2
    have h2 := hn _ h1.1
    rw [h1.2] at h2
    exact h2.mono fun g hg _ _ => ⟨hu, hg⟩

end Stationary

/-! ## Complete metrizability -/

section Complete

theorem add_nat_inj {h h' : Ordinal.{0}} (hh : IsSuccLimit h) (hh' : IsSuccLimit h') {m n : ℕ}
    (he : h + (m : Ordinal) = h' + (n : Ordinal)) : h = h' ∧ m = n := by
  have key : ∀ {h h' : Ordinal.{0}}, IsSuccLimit h → ∀ (m r : ℕ), h + (m : Ordinal) = h' + ((m + r : ℕ) : Ordinal) →
      h = h' ∧ r = 0 := by
    intro h h' hh m
    induction m with
    | zero =>
      intro r he
      cases r with
      | zero => exact ⟨by simpa using he, rfl⟩
      | succ r =>
        exfalso
        have h1 : h = h' + ((r + 1 : ℕ) : Ordinal) := by simpa using he
        rw [h1] at hh
        exact not_limit_add _ _ hh
    | succ m ih =>
      intro r he
      refine ih r ?_
      have h1 : m + 1 + r = (m + r) + 1 := by omega
      rw [h1, Nat.cast_succ, Nat.cast_succ, ← add_assoc, ← add_assoc, ← Order.succ_eq_add_one,
        ← Order.succ_eq_add_one] at he
      exact Order.succ_injective he
  rcases le_total m n with hmn | hmn
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
    obtain ⟨h1, h2⟩ := key hh m r he
    exact ⟨h1, by omega⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
    obtain ⟨h1, h2⟩ := key hh' n r he.symm
    exact ⟨h1.symm, by omega⟩

theorem exists_ladder : ∃ lad : Ordinal.{0} → ℕ → Ordinal.{0}, ∀ g, IsSuccLimit g → g < ω₁ →
    Monotone (lad g) ∧ (∀ n, lad g n < g) ∧ ∀ a < g, ∃ n, a ≤ lad g n := by
  have h : ∀ g : Ordinal.{0}, ∃ l : ℕ → Ordinal.{0}, IsSuccLimit g → g < ω₁ →
      Monotone l ∧ (∀ n, l n < g) ∧ ∀ a < g, ∃ n, a ≤ l n := by
    intro g
    by_cases hg : IsSuccLimit g ∧ g < ω₁
    · have hne : (Iio g).Nonempty := by
        by_contra hcon
        refine hg.1.1 fun a _ => ?_
        by_contra h1
        exact hcon ⟨a, not_le.1 h1⟩
      obtain ⟨e, he⟩ := (countable_Iio hg.2).exists_eq_range hne
      have h1 : ∀ n, e n < g := fun n => by
        have : e n ∈ Iio g := he ▸ mem_range_self n
        exact this
      refine ⟨fun n => (Finset.range (n + 1)).sup' ⟨0, by simp⟩ e, fun _ _ => ⟨?_, fun n => ?_, fun a ha => ?_⟩⟩
      · intro a b hab
        exact Finset.sup'_mono e (by intro x hx; simp at hx ⊢; omega) _
      · exact (Finset.sup'_lt_iff _).2 fun i _ => h1 i
      · have : a ∈ range e := he ▸ ha
        obtain ⟨n, rfl⟩ := this
        exact ⟨n, Finset.le_sup' e (by simp)⟩
    · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
  choose lad hlad using h
  exact ⟨lad, hlad⟩

variable {L : List Ordinal.{0} → Set Ordinal.{0}}

theorem limit_unique (z : space L) {k j : ℕ} (hk : IsSuccLimit (z.1 k)) (hj : IsSuccLimit (z.1 j)) : k = j := by
  rcases lt_trichotomy k j with h | h | h
  · obtain ⟨a, -, ha⟩ := (z.2.2 k hk).2.2 j h
    rw [ha] at hj
    exact absurd hj (not_limit_add _ _)
  · exact h
  · obtain ⟨a, -, ha⟩ := (z.2.2 j hj).2.2 k h
    rw [ha] at hk
    exact absurd hk (not_limit_add _ _)

theorem isCompletelyMetrizableSpace_space (L : List Ordinal.{0} → Set Ordinal.{0}) :
    IsCompletelyMetrizableSpace (space L) := by
  classical
  obtain ⟨lad, hlad⟩ := exists_ladder
  have lad' : ∀ (z : space L) (i : ℕ), IsSuccLimit (z.1 i) → Monotone (lad (z.1 i)) ∧ (∀ n, lad (z.1 i) n < z.1 i) ∧
      ∀ a < z.1 i, ∃ n, a ≤ lad (z.1 i) n := fun z i h => hlad _ h (z.2.1 i)
  let N : ℕ → space L → Set (space L) := fun m z =>
    {y | ∀ i < m, y.1 i = z.1 i ∨ (IsSuccLimit (z.1 i) ∧ lad (z.1 i) m < y.1 i ∧ y.1 i ≤ z.1 i)}
  have hself : ∀ m z, z ∈ N m z := fun m z i _ => Or.inl rfl
  have hanti : ∀ {m n : ℕ} (z : space L), m ≤ n → N n z ⊆ N m z := by
    intro m n z hmn y hy i hi
    rcases hy i (by omega) with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, ((lad' z i h1).1 hmn).trans_lt h2, h3⟩
  -- the letters of the points of `N m z` at the other places
  have heq : ∀ {m : ℕ} {z y : space L}, y ∈ N m z → ∀ i < m, ¬ IsSuccLimit (z.1 i) → y.1 i = z.1 i := by
    intro m z y hy i hi h
    exact (hy i hi).resolve_right fun h1 => h h1.1
  have heq' : ∀ {m : ℕ} {z y : space L} {k : ℕ}, IsSuccLimit (z.1 k) → y ∈ N m z → ∀ i < m, i ≠ k → y.1 i = z.1 i :=
    fun hk hy i hi hik => heq hy i hi fun h => hik (limit_unique _ h hk)
  -- the place and the limit letter can be read off
  have hread : ∀ {m k k' : ℕ} {z z' y : space L}, IsSuccLimit (z.1 k) → IsSuccLimit (z'.1 k') → k < m → k' < m →
      y ∈ N (m + 1) z → y ∈ N (m + 1) z' → k = k' ∧ z.1 k = z'.1 k' := by
    intro m k k' z z' y hk hk' hkm hkm' hy hy'
    have h1 := heq' hk hy m (by omega) (by omega)
    have h2 := heq' hk' hy' m (by omega) (by omega)
    obtain ⟨a, ha, h3⟩ := (z.2.2 k hk).2.2 m hkm
    obtain ⟨a', ha', h4⟩ := (z'.2.2 k' hk').2.2 m hkm'
    have h5 := (add_nat_inj ha ha' (h3.symm.trans (h1.symm.trans (h2.trans h4)))).2
    obtain rfl : k = k' := by omega
    have h6 := heq' hk hy (k + 1) (by omega) (by omega)
    have h7 := heq' hk' hy' (k + 1) (by omega) (by omega)
    rw [(z.2.2 k hk).2.1] at h6
    rw [(z'.2.2 k hk').2.1] at h7
    exact ⟨rfl, (add_nat_inj hk hk' (h6.symm.trans h7)).1⟩
  -- B and C
  have hBC : ∀ {m k : ℕ} {z z' y : space L}, IsSuccLimit (z.1 k) → k < m → y ∈ N (m + 1) z → y ∈ N (m + 1) z' →
      N (m + 1) z' ⊆ N m z := by
    intro m k z z' y hk hkm hy hy' x hx i hi
    by_cases h : ∃ k' < m, IsSuccLimit (z'.1 k')
    · obtain ⟨k', hkm', hk'⟩ := h
      obtain ⟨rfl, h1⟩ := hread hk hk' hkm hkm' hy hy'
      by_cases hik : i = k
      · subst hik
        rcases hx i (by omega) with h2 | ⟨h2, h3, h4⟩
        · exact Or.inl (h2.trans h1.symm)
        · rw [← h1] at h3 h4
          exact Or.inr ⟨hk, ((lad' z i hk).1 (Nat.le_succ m)).trans_lt h3, h4⟩
      · left
        rw [heq' hk' hx i (by omega) hik, ← heq' hk' hy' i (by omega) hik, heq' hk hy i (by omega) hik]
    · have h2 : ¬ IsSuccLimit (z'.1 i) := fun h1 => h ⟨i, hi, h1⟩
      have h3 : x.1 i = y.1 i := by rw [heq hx i (by omega) h2, heq hy' i (by omega) h2]
      rw [h3]
      exact hanti z (Nat.le_succ m) hy i hi
  -- the star of a point
  have hstar : ∀ (m : ℕ) (x : space L), ∃ z₀ : space L, ∀ z, x ∈ N (m + 1) z → N (m + 1) z ⊆ N m z₀ := by
    intro m x
    by_cases h : ∃ z : space L, x ∈ N (m + 1) z ∧ ∃ k < m, IsSuccLimit (z.1 k)
    · obtain ⟨z₀, hx, k, hkm, hk⟩ := h
      exact ⟨z₀, fun z hz => hBC hk hkm hx hz⟩
    · refine ⟨x, fun z hz y hy i hi => Or.inl ?_⟩
      have h1 : ¬ IsSuccLimit (z.1 i) := fun h1 => h ⟨z, hz, i, hi, h1⟩
      rw [heq hy i (by omega) h1, heq hz i (by omega) h1]
  let V : ℕ → Set (space L × space L) := fun m => {p | ∃ z, p.1 ∈ N m z ∧ p.2 ∈ N m z}
  have hVanti : ∀ {m n : ℕ}, m ≤ n → V n ⊆ V m := fun hmn p ⟨z, h1, h2⟩ => ⟨z, hanti z hmn h1, hanti z hmn h2⟩
  -- the neighbourhoods
  have hnhds : ∀ x : space L, (𝓝 x).HasBasis (fun _ : ℕ => True) (fun m => N m x) := by
    intro x
    refine ⟨fun U => ⟨fun hU => ?_, fun ⟨m, _, hm⟩ => mem_of_superset ?_ hm⟩⟩
    · obtain ⟨W, hW, hWU⟩ := mem_nhds_subtype _ x U |>.1 hU
      rw [nhds_pi, Filter.mem_pi] at hW
      obtain ⟨I, hI, u, hu, huW⟩ := hW
      have h1 : ∀ i, ∃ n, ∀ y : Ordinal.{0}, (y = x.1 i ∨ (IsSuccLimit (x.1 i) ∧ lad (x.1 i) n < y ∧ y ≤ x.1 i)) → y ∈ u i := by
        intro i
        by_cases hi : IsSuccLimit (x.1 i)
        · obtain ⟨a, ha, h2⟩ := exists_Ioc_subset_of_mem_nhds (hu i) ⟨_, (lad' x i hi).2.1 0⟩
          obtain ⟨n, hn⟩ := (lad' x i hi).2.2 a ha
          refine ⟨n, fun y hy => ?_⟩
          rcases hy with rfl | ⟨-, h3, h4⟩
          · exact mem_of_mem_nhds (hu i)
          · exact h2 ⟨hn.trans_lt h3, h4⟩
        · refine ⟨0, fun y hy => ?_⟩
          rcases hy with rfl | ⟨h3, -⟩
          · exact mem_of_mem_nhds (hu i)
          · exact absurd h3 hi
      choose n hn using h1
      refine ⟨hI.toFinset.sup (fun i => max (n i) (i + 1)), trivial, fun y hy => hWU (huW fun i hi => ?_)⟩
      have h2 : max (n i) (i + 1) ≤ hI.toFinset.sup (fun i => max (n i) (i + 1)) :=
        Finset.le_sup (f := fun i => max (n i) (i + 1)) (hI.mem_toFinset.2 hi)
      refine hn i _ ?_
      rcases hy i (by omega) with h3 | ⟨h3, h4, h5⟩
      · exact Or.inl h3
      · exact Or.inr ⟨h3, ((lad' x i h3).1 (by omega)).trans_lt h4, h5⟩
    · have h1 : ∀ i ∈ Iio m, ∀ᶠ y : space L in 𝓝 x,
          (y.1 i = x.1 i ∨ (IsSuccLimit (x.1 i) ∧ lad (x.1 i) m < y.1 i ∧ y.1 i ≤ x.1 i)) := by
        intro i _
        have hc : Tendsto (fun y : space L => y.1 i) (𝓝 x) (𝓝 (x.1 i)) :=
          ((continuous_apply i).comp continuous_subtype_val).tendsto x
        by_cases hi : IsSuccLimit (x.1 i)
        · have h2 : Ioo (lad (x.1 i) m) (Order.succ (x.1 i)) ∈ 𝓝 (x.1 i) :=
            Ioo_mem_nhds ((lad' x i hi).2.1 m) (Order.lt_succ _)
          exact (hc.eventually h2).mono fun y hy => Or.inr ⟨hi, hy.1, Order.lt_succ_iff.1 hy.2⟩
        · have h2 : ({x.1 i} : Set Ordinal.{0}) ∈ 𝓝 (x.1 i) := (SuccOrder.isOpen_singleton_iff.2 hi).mem_nhds rfl
          exact (hc.eventually h2).mono fun y hy => Or.inl hy
      exact (Filter.eventually_all_finite (Set.finite_Iio m)).2 h1
  -- balls and neighbourhoods
  have hball : ∀ (x : space L) (m : ℕ), ∃ n, ∀ y, (x, y) ∈ V n → y ∈ N m x := by
    intro x m
    by_cases h : ∃ k, IsSuccLimit (x.1 k)
    · obtain ⟨k, hk⟩ := h
      refine ⟨max m (k + 1) + 1, fun y ⟨z, h1, h2⟩ => ?_⟩
      exact hanti x (le_max_left _ _) (hBC hk (by omega) (hself _ x) h1 h2)
    · have h1 : ∀ k, ∃ n, ∀ g, IsSuccLimit g → g < ω₁ → x.1 (k + 1) = g + ((k + 1 : ℕ) : Ordinal) → x.1 k < g →
          x.1 k ≤ lad g n := by
        intro k
        by_cases h2 : ∃ g, IsSuccLimit g ∧ g < ω₁ ∧ x.1 (k + 1) = g + ((k + 1 : ℕ) : Ordinal) ∧ x.1 k < g
        · obtain ⟨g, h3, h4, h5, h6⟩ := h2
          obtain ⟨n, hn⟩ := (hlad g h3 h4).2.2 _ h6
          refine ⟨n, fun g' h3' _ h5' _ => ?_⟩
          rw [← (add_nat_inj h3 h3' (h5.symm.trans h5')).1]
          exact hn
        · exact ⟨0, fun g h3 h4 h5 h6 => absurd ⟨g, h3, h4, h5, h6⟩ h2⟩
      choose n hn using h1
      refine ⟨(Finset.range m).sup n + m + 1, fun y ⟨z, h1, h2⟩ i hi => Or.inl ?_⟩
      have h3 : ¬ IsSuccLimit (z.1 i) := by
        intro hz
        have h4 : x.1 i < z.1 i := by
          rcases h1 i (by omega) with h5 | ⟨-, -, h5⟩
          · exact absurd (h5 ▸ hz) fun h6 => h ⟨i, h6⟩
          · exact lt_of_le_of_ne h5 fun h6 => h ⟨i, h6 ▸ hz⟩
        have h5 : x.1 (i + 1) = z.1 (i + 1) := heq' hz h1 (i + 1) (by omega) (by omega)
        have h6 := hn i (z.1 i) hz (z.2.1 i) (h5.trans (z.2.2 i hz).2.1) h4
        have h7 : n i ≤ (Finset.range m).sup n := Finset.le_sup (f := n) (Finset.mem_range.2 hi)
        rcases h1 i (by omega) with h8 | ⟨-, h8, -⟩
        · exact absurd h8 h4.ne
        · exact absurd (h6.trans ((lad' z i hz).1 (by omega))) (not_le.2 h8)
      rw [heq h2 i (by omega) h3, heq h1 i (by omega) h3]
  -- the uniformity
  let B : FilterBasis (space L × space L) :=
    { sets := range V
      nonempty := ⟨V 0, 0, rfl⟩
      inter_sets := by
        rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
        exact ⟨V (max m n), ⟨_, rfl⟩, fun p hp => ⟨hVanti (le_max_left _ _) hp, hVanti (le_max_right _ _) hp⟩⟩ }
  have hB : B.filter.HasBasis (fun _ : ℕ => True) V := by
    refine ⟨fun s => ?_⟩
    rw [FilterBasis.mem_filter_iff]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, h⟩
      exact ⟨m, trivial, h⟩
    · rintro ⟨m, -, h⟩
      exact ⟨V m, ⟨m, rfl⟩, h⟩
  let core : UniformSpace.Core (space L) := UniformSpace.Core.mkOfBasis B
    (by rintro _ ⟨m, rfl⟩ x; exact ⟨x, hself m x, hself m x⟩)
    (by rintro _ ⟨m, rfl⟩; exact ⟨V m, ⟨m, rfl⟩, fun p ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩⟩)
    (by
      rintro _ ⟨m, rfl⟩
      refine ⟨V (m + 1), ⟨m + 1, rfl⟩, ?_⟩
      rintro ⟨a, b⟩ ⟨c, ⟨z, h1, h2⟩, ⟨z', h3, h4⟩⟩
      obtain ⟨z₀, hz₀⟩ := hstar m c
      exact ⟨z₀, hz₀ z h2 h1, hz₀ z' h3 h4⟩)
  let u : UniformSpace (space L) := UniformSpace.ofCoreEq core instTopologicalSpaceSubtype (by
    refine TopologicalSpace.ext_nhds fun x => ?_
    rw [UniformSpace.Core.nhds_toTopologicalSpace]
    refine (hnhds x).ext (hB.comap _) ?_ ?_
    · intro m _
      obtain ⟨n, hn⟩ := hball x m
      exact ⟨n, trivial, fun y hy => hn y hy⟩
    · intro m _
      exact ⟨m, trivial, fun y hy => ⟨x, hself m x, hy⟩⟩)
  have hU : (𝓤 (space L)).HasBasis (fun _ : ℕ => True) V := hB
  have : (𝓤 (space L)).IsCountablyGenerated := hU.isCountablyGenerated
  have : CompleteSpace (space L) := by
    refine UniformSpace.complete_of_convergent_controlled_sequences (fun m => V (m + 1))
      (fun m => hU.mem_of_mem trivial) fun p hp => ?_
    have h1 : ∀ m, ∃ z : space L, ∀ j, m ≤ j → p j ∈ N m z := by
      intro m
      obtain ⟨z₀, hz₀⟩ := hstar m (p m)
      refine ⟨z₀, fun j hj => ?_⟩
      obtain ⟨z, h2, h3⟩ := hp m m j le_rfl hj
      exact hz₀ z h2 h3
    choose z hz using h1
    by_cases hk : ∃ k, ∀ M, ∃ m ≥ M, IsSuccLimit ((z m).1 k)
    · obtain ⟨k, hk⟩ := hk
      choose q hq hql using hk
      have h2 : ∀ m m' : ℕ, k + 2 ≤ m → k + 2 ≤ m' → IsSuccLimit ((z m).1 k) → IsSuccLimit ((z m').1 k) →
          ∀ i, i < m → i < m' → (z m).1 i = (z m').1 i := by
        intro m m' hm hm' h3 h4 i hi hi'
        have h5 := hz m (max m m') (le_max_left _ _)
        have h6 := hz m' (max m m') (le_max_right _ _)
        by_cases hik : i = k
        · subst hik
          have h7 := heq' h3 h5 (i + 1) (by omega) (by omega)
          have h8 := heq' h4 h6 (i + 1) (by omega) (by omega)
          rw [((z m).2.2 i h3).2.1] at h7
          rw [((z m').2.2 i h4).2.1] at h8
          exact (add_nat_inj h3 h4 (h7.symm.trans h8)).1
        · rw [← heq' h3 h5 i hi hik, ← heq' h4 h6 i hi' hik]
      let r : ℕ → ℕ := fun i => q (max (k + 2) (i + 2))
      have hr : ∀ i, k + 2 ≤ r i ∧ i + 2 ≤ r i := fun i =>
        ⟨(le_max_left _ _).trans (hq _), (le_max_right _ _).trans (hq _)⟩
      let x : ℕ → Ordinal.{0} := fun i => (z (r i)).1 i
      have hx : ∀ m, k + 2 ≤ m → IsSuccLimit ((z m).1 k) → ∀ i < m, x i = (z m).1 i := fun m hm h3 i hi =>
        h2 _ _ (hr i).1 hm (hql _) h3 i (by have := (hr i).2; omega) hi
      have hxk : IsSuccLimit (x k) := hql _
      have hxmem : x ∈ space L := by
        refine ⟨fun i => (z (r i)).2.1 i, fun i hi => ?_⟩
        have hik : i = k := by
          have h4 := hx (r i) (hr i).1 (hql _) i (by have := (hr i).2; omega)
          rw [h4] at hi
          exact limit_unique _ hi (hql _)
        subst hik
        obtain ⟨h5, h6, -⟩ := (z (r i)).2.2 i (hql _)
        refine ⟨?_, ?_, fun j hj => ?_⟩
        · have h7 : pre x i = pre (z (r i)).1 i := by
            refine List.map_congr_left fun l hl => ?_
            have := List.mem_range.1 hl
            exact hx (r i) (hr i).1 (hql _) l (by have := (hr i).2; omega)
          rw [h7]
          exact h5
        · rw [hx (r i) (hr i).1 (hql _) (i + 1) (by have := (hr i).2; omega)]
          exact h6
        · exact ((z (r j)).2.2 i (hql _)).2.2 j hj
      refine ⟨⟨x, hxmem⟩, (hnhds _).tendsto_right_iff.2 fun m _ => ?_⟩
      have hm := hq (max (k + 2) m)
      filter_upwards [eventually_ge_atTop (q (max (k + 2) m))] with j hj
      refine hanti _ ((le_max_right _ _).trans hm) fun i hi => ?_
      have h4 := hx _ ((le_max_left _ _).trans hm) (hql _) i hi
      change (p j).1 i = x i ∨ (IsSuccLimit (x i) ∧ lad (x i) _ < (p j).1 i ∧ (p j).1 i ≤ x i)
      rw [h4]
      exact hz _ j hj i hi
    · push Not at hk
      choose M hM using hk
      let r : ℕ → ℕ := fun i => max (M i) (i + 1)
      let x : ℕ → Ordinal.{0} := fun i => (z (r i)).1 i
      have hlim : ∀ i, ¬ IsSuccLimit (x i) := fun i => hM i (r i) (le_max_left _ _)
      have hxmem : x ∈ space L := ⟨fun i => (z (r i)).2.1 i, fun i hi => absurd hi (hlim i)⟩
      refine ⟨⟨x, hxmem⟩, (hnhds _).tendsto_right_iff.2 fun m _ => ?_⟩
      filter_upwards [eventually_ge_atTop ((Finset.range m).sup r)] with j hj
      intro i hi
      left
      have h3 : r i ≤ j := (Finset.le_sup (f := r) (Finset.mem_range.2 hi)).trans hj
      exact heq (hz (r i) j h3) i (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _)) (hlim i)
  let : MetricSpace (space L) := UniformSpace.metricSpace (space L)
  infer_instance

end Complete

/-! ## Positive dimension -/

section Dimension

variable {L : List Ordinal.{0} → Set Ordinal.{0}}

/-- typical points that begin with `s` are in `C` -/
def Reg (C : Set (space L)) (s : List Ordinal.{0}) : Prop :=
  ∃ F : List Ordinal.{0} → Ordinal.{0}, (∀ v, F v < ω₁) ∧ ∀ t : ℕ → Ordinal.{0}, (∀ i, Ok (t i)) →
    (∀ i, F (pre t i) < t i) → ∀ h : app s t ∈ space L, (⟨app s t, h⟩ : space L) ∈ C

/-- a set of ordinary letters that is unbounded in the countable ordinals -/
def Unb (E : Set Ordinal.{0}) : Prop := (∀ b ∈ E, Ok b) ∧ ∀ a < ω₁, ∃ b ∈ E, a < b

theorem app_ok {s : List Ordinal.{0}} (hs : ∀ a ∈ s, Ok a) {t : ℕ → Ordinal.{0}} (ht : ∀ i, Ok (t i)) :
    ∀ i, Ok (app s t i) := by
  intro i
  rcases lt_or_ge i s.length with h | h
  · rw [app_lt s t i h]
    exact hs _ (List.getElem_mem h)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [app_add]
    exact ht j

theorem cons_ok {c : Ordinal.{0}} (hc : Ok c) {t : ℕ → Ordinal.{0}} (ht : ∀ i, Ok (t i)) : ∀ i, Ok (cons c t i) := by
  intro i
  cases i with
  | zero => exact hc
  | succ i => exact ht i

theorem mem_of_closed {T : Set Ordinal.{0}} (hT : IsClosed T) {g : Ordinal.{0}} (hg : IsSuccLimit g)
    (h : ∀ a < g, ∃ b ∈ T, a < b ∧ b < g) : g ∈ T := by
  by_contra hn
  have h1 : Tᶜ ∈ 𝓝 g := hT.isOpen_compl.mem_nhds hn
  have h0 : ∃ l, l < g := by
    by_contra hcon
    push Not at hcon
    exact hg.1 fun a _ => hcon a
  obtain ⟨l, hl, h2⟩ := exists_Ioc_subset_of_mem_nhds h1 h0
  obtain ⟨b, hb, h3, h4⟩ := h l hl
  exact h2 ⟨h3, h4.le⟩ hb

/-- The main step: an exceptional point that is a limit of typical points of two kinds. -/
theorem limit_point {s : List Ordinal.{0}} (hs : ∀ a ∈ s, Ok a) (hL : Stat (L s)) {E₁ E₂ : Set Ordinal.{0}}
    (h₁ : Unb E₁) (h₂ : Unb E₂) {C₁ C₂ : Set (space L)} (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    (hE₁ : ∀ b ∈ E₁, Reg C₁ (s ++ [b])) (hE₂ : ∀ b ∈ E₂, Reg C₂ (s ++ [b])) :
    ∃ p : space L, p ∈ C₁ ∧ p ∈ C₂ ∧ pre p.1 s.length = s ∧ IsSuccLimit (p.1 s.length) := by
  classical
  have hF : ∀ {E : Set Ordinal.{0}} {C : Set (space L)}, (∀ b ∈ E, Reg C (s ++ [b])) →
      ∃ F : Ordinal.{0} → List Ordinal.{0} → Ordinal.{0}, (∀ b v, F b v < ω₁) ∧ ∀ b ∈ E, ∀ t : ℕ → Ordinal.{0},
        (∀ i, Ok (t i)) → (∀ i, F b (pre t i) < t i) → ∀ h : app (s ++ [b]) t ∈ space L,
          (⟨app (s ++ [b]) t, h⟩ : space L) ∈ C := by
    intro E C hE
    have h1 : ∀ b, ∃ F : List Ordinal.{0} → Ordinal.{0}, (∀ v, F v < ω₁) ∧ (b ∈ E → ∀ t : ℕ → Ordinal.{0},
        (∀ i, Ok (t i)) → (∀ i, F (pre t i) < t i) → ∀ h : app (s ++ [b]) t ∈ space L,
          (⟨app (s ++ [b]) t, h⟩ : space L) ∈ C) := by
      intro b
      by_cases hb : b ∈ E
      · obtain ⟨F, h2, h3⟩ := hE b hb
        exact ⟨F, h2, fun _ => h3⟩
      · exact ⟨fun _ => 0, fun _ => Ordinal.omega_pos 1, fun h => absurd h hb⟩
    choose F h2 h3 using h1
    exact ⟨F, h2, h3⟩
  obtain ⟨F₁, hF₁, hF₁'⟩ := hF hE₁
  obtain ⟨F₂, hF₂, hF₂'⟩ := hF hE₂
  have hn : ∀ {E : Set Ordinal.{0}}, Unb E → ∃ N : Ordinal.{0} → Ordinal.{0}, ∀ a < ω₁, N a ∈ E ∧ a < N a := by
    intro E hE
    have h1 : ∀ a : Ordinal.{0}, ∃ b, a < ω₁ → b ∈ E ∧ a < b := by
      intro a
      by_cases ha : a < ω₁
      · obtain ⟨b, hb⟩ := hE.2 a ha
        exact ⟨b, fun _ => hb⟩
      · exact ⟨0, fun h => absurd h ha⟩
    choose N hN using h1
    exact ⟨N, hN⟩
  obtain ⟨N₁, hN₁⟩ := hn h₁
  obtain ⟨N₂, hN₂⟩ := hn h₂
  obtain ⟨g, hgL, hlim, hg, hcl⟩ := hL
    (fun a => max (max (N₁ a) (N₂ a)) (max (F₁ a []) (F₂ a []))) (fun a ha =>
      max_lt (max_lt (h₁.1 _ (hN₁ a ha).1).1 (h₂.1 _ (hN₂ a ha).1).1) (max_lt (hF₁ _ _) (hF₂ _ _)))
  have hcl1 : ∀ a < g, N₁ a < g ∧ N₂ a < g ∧ F₁ a [] < g ∧ F₂ a [] < g := by
    intro a ha
    have := hcl a ha
    simp only [max_lt_iff] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
  have hcount := countable_Iio hg
  -- the tail
  obtain ⟨t, ht⟩ := exists_seq (fun (v : List Ordinal.{0}) (c : Ordinal.{0}) =>
      (v = [] → c = g + ((s.length + 1 : ℕ) : Ordinal)) ∧
      (c < ω₁ ∧ ∃ h : Ordinal.{0}, IsSuccLimit h ∧ c = h + ((s.length + 1 : ℕ) : Ordinal)) ∧
      ∀ b < g, F₁ b v < c ∧ F₂ b v < c) (by
    intro v
    by_cases hv : v = []
    · subst hv
      refine ⟨g + ((s.length + 1 : ℕ) : Ordinal), fun _ => rfl, ⟨add_nat_lt_omega1 hg _, g, hlim, rfl⟩, fun b hb => ?_⟩
      have h3 : g ≤ g + ((s.length + 1 : ℕ) : Ordinal) := le_self_add
      exact ⟨(hcl1 b hb).2.2.1.trans_le h3, (hcl1 b hb).2.2.2.trans_le h3⟩
    · obtain ⟨b₁, hb₁, h3⟩ := exists_bound hcount (H := fun b => F₁ b v) (fun b _ => hF₁ b v)
      obtain ⟨b₂, hb₂, h4⟩ := exists_bound hcount (H := fun b => F₂ b v) (fun b _ => hF₂ b v)
      obtain ⟨h, h5, h6, h7, -⟩ := stat_Ioi (max_lt hb₁ hb₂) (fun _ => 0) (fun _ _ => Ordinal.omega_pos 1)
      have h8 : h ≤ h + ((s.length + 1 : ℕ) : Ordinal) := le_self_add
      refine ⟨h + ((s.length + 1 : ℕ) : Ordinal), fun h => absurd h hv, ⟨add_nat_lt_omega1 h7 _, h, h6, rfl⟩,
        fun b hb => ⟨?_, ?_⟩⟩
      · exact ((h3 b hb).trans (le_max_left _ _)).trans_lt (h5.trans_le h8)
      · exact ((h4 b hb).trans (le_max_right _ _)).trans_lt (h5.trans_le h8))
  have ht0 : t 0 = g + ((s.length + 1 : ℕ) : Ordinal) := (ht 0).1 rfl
  have htok : ∀ i, Ok (t i) := by
    intro i
    obtain ⟨h1, h, -, h2⟩ := (ht i).2.1
    exact ⟨h1, by rw [h2]; exact not_limit_add h _⟩
  have hp : app s (cons g t) ∈ space L := exceptional_mem hs hgL hg ht0 fun j => (ht j).2.1
  have hcont : Continuous fun b : Ordinal.{0} => app s (cons b t) := by
    refine continuous_pi fun i => ?_
    rcases lt_or_ge i s.length with h | h
    · have : (fun b : Ordinal.{0} => app s (cons b t) i) = fun _ => s[i] := funext fun b => app_lt s _ i h
      rw [this]
      exact continuous_const
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have : (fun b : Ordinal.{0} => app s (cons b t) (s.length + j)) = fun b => cons b t j :=
        funext fun b => app_add s _ j
      rw [this]
      cases j with
      | zero => exact continuous_id
      | succ j => exact continuous_const
  have hmain : ∀ {E : Set Ordinal.{0}} {C : Set (space L)} (F : Ordinal.{0} → List Ordinal.{0} → Ordinal.{0}),
      Unb E → IsClosed C → (∀ b ∈ E, ∀ t : ℕ → Ordinal.{0}, (∀ i, Ok (t i)) → (∀ i, F b (pre t i) < t i) →
        ∀ h : app (s ++ [b]) t ∈ space L, (⟨app (s ++ [b]) t, h⟩ : space L) ∈ C) →
      (∀ a < g, ∃ b ∈ E, a < b ∧ b < g) → (∀ b < g, ∀ i, F b (pre t i) < t i) →
      (⟨app s (cons g t), hp⟩ : space L) ∈ C := by
    intro E C F hE hC hF hN hFt
    obtain ⟨K, hK, rfl⟩ := isClosed_induced_iff.1 hC
    refine mem_of_closed (hK.preimage hcont) hlim fun a ha => ?_
    obtain ⟨b, hb, h1, h2⟩ := hN a ha
    refine ⟨b, ?_, h1, h2⟩
    have h3 : app (s ++ [b]) t = app s (cons b t) := by rw [app_append]; rfl
    have h4 : app (s ++ [b]) t ∈ space L := by
      rw [h3]
      exact ordinary_mem (app_ok hs (cons_ok (hE.1 b hb) htok))
    have h5 := hF b hb t htok (hFt b h2) h4
    change app s (cons b t) ∈ K
    rw [← h3]
    exact h5
  refine ⟨⟨app s (cons g t), hp⟩, ?_, ?_, pre_app_self _ _, ?_⟩
  · exact hmain F₁ h₁ hC₁ hF₁' (fun a ha => ⟨N₁ a, (hN₁ a (ha.trans hg)).1, (hN₁ a (ha.trans hg)).2, (hcl1 a ha).1⟩)
      fun b hb i => ((ht i).2.2 b hb).1
  · exact hmain F₂ h₂ hC₂ hF₂' (fun a ha => ⟨N₂ a, (hN₂ a (ha.trans hg)).1, (hN₂ a (ha.trans hg)).2, (hcl1 a ha).2.1⟩)
      fun b hb i => ((ht i).2.2 b hb).2
  · have h1 : app s (cons g t) s.length = g := app_add s (cons g t) 0
    change IsSuccLimit (app s (cons g t) s.length)
    rw [h1]
    exact hlim

theorem reg_of_bounded {C : Set (space L)} {s : List Ordinal.{0}} {a : Ordinal.{0}} (ha : a < ω₁)
    (h : ∀ b, Ok b → a < b → Reg C (s ++ [b])) : Reg C s := by
  classical
  have h1 : ∀ b : Ordinal.{0}, ∃ F : List Ordinal.{0} → Ordinal.{0}, (∀ v, F v < ω₁) ∧ (Ok b → a < b →
      ∀ t : ℕ → Ordinal.{0}, (∀ i, Ok (t i)) → (∀ i, F (pre t i) < t i) → ∀ h : app (s ++ [b]) t ∈ space L,
          (⟨app (s ++ [b]) t, h⟩ : space L) ∈ C) := by
    intro b
    by_cases hb : Ok b ∧ a < b
    · obtain ⟨F, h2, h3⟩ := h b hb.1 hb.2
      exact ⟨F, h2, fun _ _ => h3⟩
    · exact ⟨fun _ => 0, fun _ => Ordinal.omega_pos 1, fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩
  choose F h2 h3 using h1
  refine ⟨fun v => match v with
    | [] => a
    | b :: v => F b v, ?_, ?_⟩
  · intro v
    cases v with
    | nil => exact ha
    | cons b v => exact h2 b v
  · intro t ht htF hmem
    have h4 : t = cons (t 0) fun i => t (i + 1) := by
      funext i
      cases i <;> rfl
    have h5 : app s t = app (s ++ [t 0]) fun i => t (i + 1) := by
      rw [app_append]
      exact congrArg _ h4
    have h6 := h3 (t 0) (ht 0) (htF 0) (fun i => t (i + 1)) (fun i => ht (i + 1)) (fun i => by
      have h7 := htF (i + 1)
      rw [h4, pre_cons] at h7
      exact h7) (h5 ▸ hmem)
    have h8 : (⟨app s t, hmem⟩ : space L) = ⟨app (s ++ [t 0]) fun i => t (i + 1), h5 ▸ hmem⟩ := Subtype.ext h5
    rw [h8]
    exact h6

theorem reg_step {C : Set (space L)} (hC : IsClopen C) {s : List Ordinal.{0}} (hs : ∀ a ∈ s, Ok a) (hL : Stat (L s))
    (h : ∀ b, Ok b → Reg C (s ++ [b]) ∨ Reg Cᶜ (s ++ [b])) : Reg C s ∨ Reg Cᶜ s := by
  by_cases h1 : Unb {b | Ok b ∧ Reg C (s ++ [b])}
  · by_cases h2 : Unb {b | Ok b ∧ Reg Cᶜ (s ++ [b])}
    · obtain ⟨p, h3, h4, -⟩ := limit_point hs hL h1 h2 hC.1 hC.compl.1 (fun b hb => hb.2) (fun b hb => hb.2)
      exact absurd h3 h4
    · left
      have h3 : ∃ a < ω₁, ∀ b, Ok b → a < b → ¬ Reg Cᶜ (s ++ [b]) := by
        by_contra hcon
        push Not at hcon
        refine h2 ⟨fun b hb => hb.1, fun a ha => ?_⟩
        obtain ⟨b, h4, h5, h6⟩ := hcon a ha
        exact ⟨b, ⟨h4, h6⟩, h5⟩
      obtain ⟨a, ha, h4⟩ := h3
      exact reg_of_bounded ha fun b hb hab => (h b hb).resolve_right (h4 b hb hab)
  · right
    have h3 : ∃ a < ω₁, ∀ b, Ok b → a < b → ¬ Reg C (s ++ [b]) := by
      by_contra hcon
      push Not at hcon
      refine h1 ⟨fun b hb => hb.1, fun a ha => ?_⟩
      obtain ⟨b, h4, h5, h6⟩ := hcon a ha
      exact ⟨b, ⟨h4, h6⟩, h5⟩
    obtain ⟨a, ha, h4⟩ := h3
    exact reg_of_bounded ha fun b hb hab => (h b hb).resolve_left (h4 b hb hab)

theorem ok_zero : Ok (0 : Ordinal.{0}) :=
  ⟨Ordinal.omega_pos 1, fun h => h.1 fun a _ => by simp⟩

theorem reg_or {C : Set (space L)} (hC : IsClopen C) (hL : ∀ u : List Ordinal.{0}, (∀ a ∈ u, a < ω₁) → Stat (L u))
    {s : List Ordinal.{0}} (hs : ∀ a ∈ s, Ok a) : Reg C s ∨ Reg Cᶜ s := by
  by_contra hcon
  let K : List Ordinal.{0} → Prop := fun v => (∀ a ∈ v, Ok a) ∧ ¬ (Reg C (s ++ v) ∨ Reg Cᶜ (s ++ v))
  obtain ⟨z, hz⟩ := exists_seq (fun v c => Ok c ∧ (K v → K (v ++ [c]))) (by
    intro v
    by_cases hv : K v
    · have hsv : ∀ a ∈ s ++ v, Ok a := by
        intro a ha
        rcases List.mem_append.1 ha with h | h
        exacts [hs a h, hv.1 a h]
      have h1 : ∃ b, Ok b ∧ ¬ (Reg C (s ++ v ++ [b]) ∨ Reg Cᶜ (s ++ v ++ [b])) := by
        by_contra h2
        push Not at h2
        exact hv.2 (reg_step hC hsv (hL _ fun a ha => (hsv a ha).1) h2)
      obtain ⟨b, hb, h2⟩ := h1
      refine ⟨b, hb, fun _ => ⟨?_, by rwa [← List.append_assoc]⟩⟩
      intro a ha
      rcases List.mem_append.1 ha with h | h
      · exact hv.1 a h
      · rw [List.mem_singleton.1 h]; exact hb
    · exact ⟨0, ok_zero, fun h => absurd h hv⟩)
  have hK : ∀ n, K (pre z n) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [pre], by simpa [pre] using hcon⟩
    | succ n ih =>
      rw [pre_succ]
      exact (hz n).2 ih
  have hzok : ∀ i, Ok (z i) := fun i => (hz i).1
  have hx : app s z ∈ space L := ordinary_mem (app_ok hs hzok)
  have hcyl : ∀ (D : Set (space L)) (n : ℕ), (∀ y : space L, pre y.1 n = pre (app s z) n → y ∈ D) →
      Reg D (s ++ pre z n) := by
    intro D n h
    refine ⟨fun _ => 0, fun _ => Ordinal.omega_pos 1, fun t _ _ hmem => h _ ?_⟩
    have h1 : (s ++ pre z n).length = s.length + n := by simp [pre_length]
    have h2 : pre (app (s ++ pre z n) t) (s.length + n) = pre (app s z) (s.length + n) := by
      rw [pre_app, ← h1, pre_app_self]
    have h3 := congrArg (List.take n) h2
    rwa [take_pre _ (Nat.le_add_left n s.length), take_pre _ (Nat.le_add_left n s.length)] at h3
  by_cases hxC : (⟨app s z, hx⟩ : space L) ∈ C
  · obtain ⟨n, hn⟩ := exists_pre_subset hC.2 hxC
    exact (hK n).2 (Or.inl (hcyl C n hn))
  · obtain ⟨n, hn⟩ := exists_pre_subset hC.compl.2 hxC
    exact (hK n).2 (Or.inr (hcyl Cᶜ n hn))

/-- `dim ≠ 0`: two disjoint closed sets that are not separated by a clopen set -/
theorem not_separated (hL : ∀ u : List Ordinal.{0}, (∀ a ∈ u, a < ω₁) → Stat (L u)) :
    ∃ A B : Set (space L), IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧
      ¬ ∃ C : Set (space L), IsClopen C ∧ A ⊆ C ∧ Disjoint C B := by
  have hopen : ∀ i, IsOpen {x : space L | ¬ IsSuccLimit (x.1 i)} := by
    intro i
    have h1 : IsOpen {a : Ordinal.{0} | ¬ IsSuccLimit a} := by
      rw [isOpen_iff_mem_nhds]
      intro a ha
      have : IsOpen ({a} : Set Ordinal.{0}) := SuccOrder.isOpen_singleton_iff.2 ha
      exact Filter.mem_of_superset (this.mem_nhds rfl) (by rintro b rfl; exact ha)
    have h2 : Continuous fun x : space L => x.1 i := (continuous_apply i).comp continuous_subtype_val
    exact h1.preimage h2
  refine ⟨{x | IsSuccLimit (x.1 0)}, {x | IsSuccLimit (x.1 1)}, ?_, ?_, ?_, ?_⟩
  · exact ⟨hopen 0⟩
  · exact ⟨hopen 1⟩
  · rw [Set.disjoint_left]
    intro x h0 h1
    obtain ⟨-, h2, -⟩ := x.2.2 0 h0
    have h3 : IsSuccLimit (x.1 (0 + 1)) := h1
    rw [h2] at h3
    exact not_limit_add _ 0 h3
  · rintro ⟨C, hC, hA, hB⟩
    have hsplit : ∀ {D : Set (space L)} {s : List Ordinal.{0}}, Reg D s → ∃ a < ω₁, ∀ b, Ok b → a < b → Reg D (s ++ [b]) := by
      rintro D s ⟨F, h1, h2⟩
      refine ⟨F [], h1 [], fun b hb hab => ⟨fun v => F (b :: v), fun v => h1 _, fun t ht htF hmem => ?_⟩⟩
      have h3 : app (s ++ [b]) t = app s (cons b t) := by rw [app_append]; rfl
      have h4 := h2 (cons b t) (cons_ok hb ht) (fun i => by
        cases i with
        | zero => exact hab
        | succ i => rw [pre_cons]; exact htF i) (h3 ▸ hmem)
      have h5 : (⟨app (s ++ [b]) t, hmem⟩ : space L) = ⟨app s (cons b t), h3 ▸ hmem⟩ := Subtype.ext h3
      rw [h5]
      exact h4
    have hunb : ∀ a < ω₁, Unb {b | Ok b ∧ a < b} := by
      intro a ha
      refine ⟨fun b hb => hb.1, fun c hc => ⟨Order.succ (max a c), ⟨⟨succ_lt_omega1 (max_lt ha hc), ?_⟩, ?_⟩, ?_⟩⟩
      · exact fun hl => absurd hl (Order.not_isSuccLimit_succ _)
      · exact (le_max_left a c).trans_lt (Order.lt_succ _)
      · exact (le_max_right a c).trans_lt (Order.lt_succ _)
    rcases reg_or hC hL (s := []) (by simp) with h | h
    · obtain ⟨a, ha, h1⟩ := hsplit h
      obtain ⟨b, hb, -⟩ := (hunb a ha).2 0 (Ordinal.omega_pos 1)
      obtain ⟨a', ha', h2⟩ := hsplit (h1 b hb.1 hb.2)
      have hs : ∀ a ∈ ([] ++ [b] : List Ordinal.{0}), Ok a := by simpa using hb.1
      obtain ⟨p, h3, -, -, h4⟩ := limit_point hs (hL _ fun a ha => (hs a ha).1) (hunb a' ha') (hunb a' ha') hC.1 hC.1
        (fun c hc => h2 c hc.1 hc.2) (fun c hc => h2 c hc.1 hc.2)
      exact Set.disjoint_left.1 hB h3 h4
    · obtain ⟨a, ha, h1⟩ := hsplit h
      obtain ⟨p, h3, -, -, h4⟩ := limit_point (s := []) (by simp) (hL _ (by simp)) (hunb a ha) (hunb a ha)
        hC.compl.1 hC.compl.1 (fun c hc => h1 c hc.1 hc.2) (fun c hc => h1 c hc.1 hc.2)
      exact h3 (hA h4)

end Dimension

/-! ## The Vietoris topology and clopen sets -/

section Vietoris

variable {L : List Ordinal.{0} → Set Ordinal.{0}}

/-- the sets near `A` in the Vietoris topology -/
def near {X : Type*} [TopologicalSpace X] (A : Set X) : Filter (Set X) := @nhds _ (TopologicalSpace.vietoris X) A

theorem near_sub {X : Type*} [TopologicalSpace X] {A W : Set X} (hW : IsOpen W) (h : ∀ x ∈ A, x ∈ W) :
    ∀ᶠ A' in near A, ∀ x ∈ A', x ∈ W := by
  let := TopologicalSpace.vietoris X
  exact hW.powerset_vietoris.mem_nhds h

theorem near_meet {X : Type*} [TopologicalSpace X] {A W : Set X} (hW : IsOpen W) (h : ∃ x ∈ A, x ∈ W) :
    ∀ᶠ A' in near A, ∃ x ∈ A', x ∈ W := by
  let := TopologicalSpace.vietoris X
  exact (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen hW).mem_nhds h

theorem cont_coord (i : ℕ) : Continuous fun x : space L => x.1 i :=
  (continuous_apply i).comp continuous_subtype_val

theorem clopen_le (i : ℕ) (a : Ordinal.{0}) : IsClopen {x : space L | x.1 i ≤ a} := by
  have h : IsClopen (Iic a) := by
    refine ⟨isClosed_Iic, ?_⟩
    rw [← Order.Iio_succ]
    exact isOpen_Iio
  exact h.preimage (cont_coord i)

theorem clopen_eq (i : ℕ) {a : Ordinal.{0}} (ha : ¬ IsSuccLimit a) : IsClopen {x : space L | x.1 i = a} := by
  have h : IsClopen ({a} : Set Ordinal.{0}) := ⟨isClosed_singleton, SuccOrder.isOpen_singleton_iff.2 ha⟩
  exact h.preimage (cont_coord i)

theorem clopen_pre (f : ℕ → ℕ) : ∀ u : List Ordinal.{0}, (∀ a ∈ u, ¬ IsSuccLimit a) →
    IsClopen {x : space L | pre (fun j => x.1 (f j)) u.length = u} := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro _
    simp [pre, isClopen_univ]
  | append_singleton u a ih =>
    intro h
    have h1 := ih fun b hb => h b (List.mem_append_left _ hb)
    have h2 := clopen_eq (L := L) (f u.length) (h a (by simp))
    convert h1.inter h2 using 1
    ext x
    simp only [List.length_append, List.length_singleton, mem_ofPred_eq, mem_inter_iff, pre_succ]
    constructor
    · intro h3
      have h4 := List.append_inj' h3 rfl
      exact ⟨h4.1, by simpa using h4.2⟩
    · rintro ⟨h3, h4⟩
      rw [h3, h4]

/-- the code of the limit letter `g` at place `k` -/
def code (g : Ordinal.{0}) (k : ℕ) : Ordinal.{0} := g + ((k + 1 : ℕ) : Ordinal)

/-- the class of the letters that may follow -/
def Cls (k : ℕ) : Set Ordinal.{0} := {a | a < ω₁ ∧ ∃ h : Ordinal.{0}, IsSuccLimit h ∧ a = h + ((k + 1 : ℕ) : Ordinal)}

end Vietoris

/-! ## Critical letters -/

section Critical

variable {L : List Ordinal.{0} → Set Ordinal.{0}}

theorem open_lt (i : ℕ) (a : Ordinal.{0}) : IsOpen {x : space L | a < x.1 i} := by
  have h := (clopen_le (L := L) i a).compl.2
  convert h using 1
  ext x
  simp

theorem code_inj {g g' : Ordinal.{0}} (hg : IsSuccLimit g) (hg' : IsSuccLimit g') {k k' : ℕ}
    (h : code g k = code g' k') : g = g' ∧ k = k' := by
  obtain ⟨h1, h2⟩ := add_nat_inj hg hg' h
  exact ⟨h1, by omega⟩

theorem code_not_limit (g : Ordinal.{0}) (k : ℕ) : ¬ IsSuccLimit (code g k) := not_limit_add g k

theorem code_lt {a h : Ordinal.{0}} (hh : IsSuccLimit h) (ha : a < h) (k : ℕ) : code a k < h := by
  unfold code
  generalize k + 1 = n
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
    exact hh.succ_lt ih

theorem code_mono {a b : Ordinal.{0}} (h : a ≤ b) (k : ℕ) : code a k ≤ code b k := by
  unfold code
  gcongr

theorem lt_code (g : Ordinal.{0}) (k : ℕ) : g < code g k := by
  unfold code
  exact lt_add_of_pos_right _ (by positivity)

theorem lim_mem (x : space L) {i : ℕ} (h : IsSuccLimit (x.1 i)) : x.1 i ∈ L (pre x.1 i) := (x.2.2 i h).1

theorem lim_code (x : space L) {i : ℕ} (h : IsSuccLimit (x.1 i)) : x.1 (i + 1) = code (x.1 i) i := (x.2.2 i h).2.1

variable (hdisj : ∀ u v g, g ∈ L u → g ∈ L v → u = v) (hlimL : ∀ u g, g ∈ L u → IsSuccLimit g ∧ g < ω₁)

end Critical

/-! ## Neighbourhoods -/

section Point

variable {L : List Ordinal.{0} → Set Ordinal.{0}} {lad : Ordinal.{0} → ℕ → Ordinal.{0}}

variable (hdisj : ∀ u v g, g ∈ L u → g ∈ L v → u = v) (hlimL : ∀ u g, g ∈ L u → IsSuccLimit g ∧ g < ω₁)

variable (hlad : ∀ g, IsSuccLimit g → g < ω₁ → Monotone (lad g) ∧ (∀ n, lad g n < g) ∧ ∀ a < g, ∃ n, a ≤ lad g n)

theorem pre_eq_iff {x y : ℕ → Ordinal.{0}} {n : ℕ} : pre x n = pre y n ↔ ∀ i < n, x i = y i := by
  simp [pre, List.map_inj_left]

/-- small neighbourhoods of an exceptional point -/
theorem exists_zone_subset {U : Set (space L)} (hU : IsOpen U) {p : space L} (hp : p ∈ U) {k : ℕ}
    (hk : IsSuccLimit (p.1 k)) (hl : (∀ n, lad (p.1 k) n < p.1 k) ∧ ∀ a < p.1 k, ∃ n, a ≤ lad (p.1 k) n)
    (hm : Monotone (lad (p.1 k))) :
    ∃ M, ∀ y : space L, (∀ i < M, i ≠ k → y.1 i = p.1 i) → lad (p.1 k) M < y.1 k → y.1 k ≤ p.1 k → y ∈ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨I, u, h1, h2⟩ := isOpen_pi_iff.1 hV p.1 hp
  have h3 : ∃ n, k ∈ I → ∀ a, lad (p.1 k) n < a → a ≤ p.1 k → a ∈ u k := by
    by_cases hkI : k ∈ I
    · obtain ⟨a, ha, h4⟩ := exists_Ioc_subset_of_mem_nhds ((h1 k hkI).1.mem_nhds (h1 k hkI).2) ⟨_, hl.1 0⟩
      obtain ⟨n, hn⟩ := hl.2 a ha
      exact ⟨n, fun _ b h5 h6 => h4 ⟨hn.trans_lt h5, h6⟩⟩
    · exact ⟨0, fun h => absurd h hkI⟩
  obtain ⟨n, hn⟩ := h3
  refine ⟨max n (I.sup id + 1), fun y h4 h5 h6 => h2 fun i hi => ?_⟩
  by_cases hik : i = k
  · subst hik
    exact hn hi _ ((hm (le_max_left _ _)).trans_lt h5) h6
  · have h7 : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    rw [h4 i (h7.trans_le (le_max_right _ _)) hik]
    exact (h1 i hi).2

end Point

/-! ## A base of clopen sets; homeomorphisms -/

section Main

section Existence

variable {L : List Ordinal.{0} → Set Ordinal.{0}}

/-- a base of clopen sets -/
theorem zeroDimensional_space (L : List Ordinal.{0} → Set Ordinal.{0}) : ZeroDimensionalSpace (space L) := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis (u := {s | IsClopen s}) (fun s hs => hs) ?_
  refine isTopologicalBasis_of_isOpen_of_nhds (fun s hs => hs.2) fun x U hx hU => ?_
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨I, u, h1, h2⟩ := isOpen_pi_iff.1 hV x.1 hx
  have h3 : ∀ i, ∃ W : Set (space L), IsClopen W ∧ x ∈ W ∧ (i ∈ I → ∀ y ∈ W, y.1 i ∈ u i) := by
    intro i
    by_cases hi : i ∈ I
    · by_cases hl : IsSuccLimit (x.1 i)
      · have h0 : ∃ l, l < x.1 i := by
          by_contra hcon
          push Not at hcon
          exact hl.1 fun a _ => hcon a
        obtain ⟨l, hl1, h4⟩ := exists_Ioc_subset_of_mem_nhds ((h1 i hi).1.mem_nhds (h1 i hi).2) h0
        exact ⟨{y | y.1 i ≤ l}ᶜ ∩ {y | y.1 i ≤ x.1 i}, (clopen_le i l).compl.inter (clopen_le i _),
          ⟨not_le.2 hl1, le_refl (x.1 i)⟩, fun _ y hy => h4 ⟨not_le.1 hy.1, hy.2⟩⟩
      · exact ⟨{y | y.1 i = x.1 i}, clopen_eq i hl, rfl, fun _ y hy => by
          have h5 : y.1 i = x.1 i := hy
          rw [h5]
          exact (h1 i hi).2⟩
    · exact ⟨univ, isClopen_univ, trivial, fun h => absurd h hi⟩
  choose W hW hxW hWu using h3
  refine ⟨⋂ i ∈ I, W i, isClopen_biInter_finset fun i _ => hW i, mem_iInter₂.2 fun i _ => hxW i, fun y hy => ?_⟩
  exact h2 fun i hi => hWu i hi y (mem_iInter₂.1 hy i hi)

end Existence

section Transport

/-- selections are transported by homeomorphisms -/
theorem hasSelection_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (hX : HasSelection (closedFamily X)) : HasSelection (closedFamily Y) := by
  obtain ⟨f, hf, hf'⟩ := hX
  let := TopologicalSpace.vietoris X
  let := TopologicalSpace.vietoris Y
  have h1 : ∀ A ∈ closedFamily Y, h ⁻¹' A ∈ closedFamily X := fun A hA =>
    ⟨hA.1.preimage h.surjective, hA.2.preimage h.continuous⟩
  have h2 : Continuous fun A : Set Y => h ⁻¹' A := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
    · have h3 : IsOpen (h '' U) := h.isOpenMap U hU
      have h4 : (fun A : Set Y => h ⁻¹' A) ⁻¹' (𝒫 U) = 𝒫 (h '' U) := by
        ext A
        simp only [mem_preimage, mem_powerset_iff]
        constructor
        · intro h5 y hy
          exact ⟨h.symm y, h5 (by simpa using hy), by simp⟩
        · intro h5 x hx
          obtain ⟨x', hx', h6⟩ := h5 hx
          rwa [← h.injective h6]
      exact (congrArg IsOpen h4).mpr h3.powerset_vietoris
    · have h3 : IsOpen (h '' U) := h.isOpenMap U hU
      have h4 : (fun A : Set Y => h ⁻¹' A) ⁻¹' {s | (s ∩ U).Nonempty} = {s | (s ∩ h '' U).Nonempty} := by
        ext A
        constructor
        · rintro ⟨x, hx, hxU⟩
          exact ⟨h x, hx, x, hxU, rfl⟩
        · rintro ⟨_, hy, x, hxU, rfl⟩
          exact ⟨x, hy, hxU⟩
      exact (congrArg IsOpen h4).mpr (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen h3)
  refine ⟨fun A => h (f (h ⁻¹' A)), ?_, fun A hA => hf' _ (h1 A hA)⟩
  exact h.continuous.comp_continuousOn (hf.comp h2.continuousOn h1)

theorem stronglyZeroDimensional_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (hX : StronglyZeroDimensional X) : StronglyZeroDimensional Y := by
  intro A B hA hB hAB
  obtain ⟨C, hC, h1, h2⟩ := hX (h ⁻¹' A) (h ⁻¹' B) (hA.preimage h.continuous) (hB.preimage h.continuous)
    (hAB.preimage h)
  refine ⟨h.symm ⁻¹' C, hC.preimage h.symm.continuous, fun y hy => h1 (by simpa using hy), ?_⟩
  rw [Set.disjoint_left]
  intro y hy hyB
  exact Set.disjoint_left.1 h2 hy (by simpa using hyB)

end Transport

end Main

end SelectionDimension

end

/-! # Part 2: selection schemes and the homogeneous space -/

/-! ## Selection schemes -/

section SchemesPart

open Set Topology TopologicalSpace Filter

namespace SelectionPowers

open SelectionDimension (near near_sub near_meet)

section Schemes

/-- A map on nonempty sets is a cut if near every nonempty set it is the intersection with one clopen set. -/
def IsCut {Y : Type*} [TopologicalSpace Y] (σ : Set Y → Set Y) : Prop :=
  ∀ P : Set Y, P.Nonempty → ∃ K : Set Y, IsClopen K ∧ (P ∩ K).Nonempty ∧ ∀ᶠ P' in near P, σ P' = P' ∩ K

/-- The maps `σ i` shrink sets to points: if every `σ i` is applied infinitely often, then a decreasing
sequence of nonempty sets converges to a point. -/
def Shrinks {Y ι : Type*} [TopologicalSpace Y] (σ : ι → Set Y → Set Y) : Prop :=
  ∀ P : ℕ → Set Y, Antitone P → (∀ n, (P n).Nonempty) → (∀ i, ∃ᶠ n in atTop, P (n + 1) ⊆ σ i (P n)) →
    ∃ p, ∀ U, IsOpen U → p ∈ U → ∃ n, P n ⊆ U

/-- A selection scheme is a sequence of cuts that shrink sets to points. -/
def HasScheme (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∃ σ : ℕ → Set Y → Set Y, (∀ i, IsCut (σ i)) ∧ Shrinks σ

variable {Y : Type*} [TopologicalSpace Y]

theorem IsCut.exists_eq {σ : Set Y → Set Y} (h : IsCut σ) {P : Set Y} (hP : P.Nonempty) :
    ∃ K : Set Y, IsClopen K ∧ (P ∩ K).Nonempty ∧ σ P = P ∩ K := by
  obtain ⟨K, h1, h2, h3⟩ := h P hP
  let := TopologicalSpace.vietoris Y
  exact ⟨K, h1, h2, h3.self_of_nhds⟩

theorem near_inter {K : Set Y} (hK : IsClopen K) (P : Set Y) : Tendsto (fun A : Set Y => A ∩ K) (near P) (near (P ∩ K)) := by
  let := TopologicalSpace.vietoris Y
  have : Continuous fun A : Set Y => A ∩ K := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
    · have h4 : (fun A : Set Y => A ∩ K) ⁻¹' (𝒫 U) = 𝒫 (U ∪ Kᶜ) := by
        ext A
        simp only [mem_preimage, mem_powerset_iff]
        exact ⟨fun h x hx => (em (x ∈ K)).imp (fun hk => h ⟨hx, hk⟩) id, fun h x hx => (h hx.1).resolve_right fun h' => h' hx.2⟩
      exact (congrArg IsOpen h4).mpr (hU.union hK.compl.2).powerset_vietoris
    · have h4 : (fun A : Set Y => A ∩ K) ⁻¹' {s | (s ∩ U).Nonempty} = {s | (s ∩ (K ∩ U)).Nonempty} := by
        ext A
        simp only [mem_preimage, mem_ofPred_eq, inter_assoc]
      exact (congrArg IsOpen h4).mpr (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (hK.2.inter hU))
  exact this.tendsto P

theorem near_image {Z : Type*} [TopologicalSpace Z] {g : Y → Z} (hg : Continuous g) (P : Set Y) :
    Tendsto (fun A : Set Y => g '' A) (near P) (near (g '' P)) := by
  let := TopologicalSpace.vietoris Y
  let := TopologicalSpace.vietoris Z
  have : Continuous fun A : Set Y => g '' A := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
    · have h4 : (fun A : Set Y => g '' A) ⁻¹' (𝒫 U) = 𝒫 (g ⁻¹' U) := by
        ext A
        simp only [mem_preimage, mem_powerset_iff, image_subset_iff]
      exact (congrArg IsOpen h4).mpr (hU.preimage hg).powerset_vietoris
    · have h4 : (fun A : Set Y => g '' A) ⁻¹' {s | (s ∩ U).Nonempty} = {s | (s ∩ g ⁻¹' U).Nonempty} := by
        ext A
        simp only [mem_preimage, mem_ofPred_eq, image_inter_nonempty_iff]
      exact (congrArg IsOpen h4).mpr (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (hU.preimage hg))
  exact this.tendsto P

/-- the iteration of the cuts, every one infinitely often -/
def iter (σ : ℕ → Set Y → Set Y) (A : Set Y) : ℕ → Set Y
  | 0 => A
  | n + 1 => σ (Nat.unpair n).1 (iter σ A n)

theorem frequently_unpair (i : ℕ) : ∃ᶠ n in atTop, (Nat.unpair n).1 = i :=
  frequently_atTop.2 fun N => ⟨Nat.pair i N, Nat.right_le_pair i N, by rw [Nat.unpair_pair]⟩

theorem iter_nonempty {σ : ℕ → Set Y → Set Y} (h : ∀ i, IsCut (σ i)) {A : Set Y} (hA : A.Nonempty) (n : ℕ) :
    (iter σ A n).Nonempty := by
  induction n with
  | zero => exact hA
  | succ n ih =>
    obtain ⟨K, -, h2, h3⟩ := (h (Nat.unpair n).1).exists_eq ih
    change (σ (Nat.unpair n).1 (iter σ A n)).Nonempty
    rwa [h3]

theorem iter_anti {σ : ℕ → Set Y → Set Y} (h : ∀ i, IsCut (σ i)) {A : Set Y} (hA : A.Nonempty) : Antitone (iter σ A) := by
  refine antitone_nat_of_succ_le fun n => ?_
  obtain ⟨K, -, -, h3⟩ := (h (Nat.unpair n).1).exists_eq (iter_nonempty h hA n)
  change σ (Nat.unpair n).1 (iter σ A n) ⊆ _
  rw [h3]
  exact inter_subset_left

theorem iter_near {σ : ℕ → Set Y → Set Y} (h : ∀ i, IsCut (σ i)) {A : Set Y} (hA : A.Nonempty) (n : ℕ) :
    ∃ K, IsClopen K ∧ (A ∩ K).Nonempty ∧ ∀ᶠ A' in near A, iter σ A' n = A' ∩ K := by
  induction n with
  | zero => exact ⟨univ, isClopen_univ, by simpa using hA, Eventually.of_forall fun A' => (inter_univ A').symm⟩
  | succ n ih =>
    obtain ⟨K, h1, h2, h3⟩ := ih
    obtain ⟨K', h4, h5, h6⟩ := h (Nat.unpair n).1 _ h2
    refine ⟨K ∩ K', h1.inter h4, by rwa [← inter_assoc], ?_⟩
    filter_upwards [h3, (near_inter h1 A).eventually h6] with A' h7 h8
    change σ (Nat.unpair n).1 (iter σ A' n) = _
    rw [h7, h8, inter_assoc]

/-- A space with a selection scheme and a base of clopen sets has a continuous selection for all nonempty
closed sets. -/
theorem HasScheme.hasSelection [Nonempty Y] [T1Space Y] [ZeroDimensionalSpace Y] (hY : HasScheme Y) :
    HasSelection (closedFamily Y) := by
  classical
  obtain ⟨σ, hσ, hs⟩ := hY
  have hex : ∀ A : Set Y, ∃ p : Y, A.Nonempty → ∀ U, IsOpen U → p ∈ U → ∃ n, iter σ A n ⊆ U := by
    intro A
    by_cases hA : A.Nonempty
    · obtain ⟨p, hp⟩ := hs (iter σ A) (iter_anti hσ hA) (iter_nonempty hσ hA) fun i =>
        (frequently_unpair i).mono fun n hn => by rw [← hn]; exact Subset.rfl
      exact ⟨p, fun _ => hp⟩
    · exact ⟨Classical.arbitrary Y, fun h => absurd h hA⟩
  choose f hf using hex
  have key : ∀ A : Set Y, A.Nonempty → ∀ n V, IsClosed V → iter σ A n ⊆ V → f A ∈ V := by
    intro A hA n V hV h
    by_contra hcon
    obtain ⟨m, hm⟩ := hf A hA Vᶜ hV.isOpen_compl hcon
    obtain ⟨y, hy⟩ := iter_nonempty hσ hA (max m n)
    exact hm (iter_anti hσ hA (le_max_left m n) hy) (h (iter_anti hσ hA (le_max_right m n) hy))
  refine ⟨f, ?_, fun A hA => key A hA.1 0 A hA.2 Subset.rfl⟩
  let := TopologicalSpace.vietoris Y
  intro A hA
  rw [ContinuousWithinAt, tendsto_nhds]
  intro U hU hAU
  obtain ⟨V, hV, hfV, hVU⟩ := exists_isClopen_mem_of_isOpen hU hAU
  obtain ⟨n, hn⟩ := hf A hA.1 V hV.2 hfV
  obtain ⟨K, h1, h2, h3⟩ := iter_near hσ hA.1 n
  have h4 : A ∩ K ⊆ V := by
    rw [← h3.self_of_nhds]
    exact hn
  have h5 : ∀ᶠ A' in near A, ∀ x ∈ A', x ∈ V ∪ Kᶜ := near_sub (hV.2.union h1.compl.2) fun x hx =>
    (em (x ∈ K)).imp (fun hk => h4 ⟨hx, hk⟩) id
  refine mem_nhdsWithin_iff_eventually.2 ?_
  filter_upwards [h3, h5] with A' h6 h7 hA'
  refine hVU (key A' hA'.1 n V hV.1 ?_)
  rw [h6]
  exact fun x hx => (h7 x hx.1).resolve_right fun h' => h' hx.2

/-- countable products -/
theorem HasScheme.pi {Y : ℕ → Type*} [∀ j, TopologicalSpace (Y j)] (h : ∀ j, HasScheme (Y j)) : HasScheme (∀ j, Y j) := by
  choose σ hσ hs using h
  refine ⟨fun n P => {y ∈ P | y (Nat.unpair n).1 ∈ σ (Nat.unpair n).1 (Nat.unpair n).2 ((fun y => y (Nat.unpair n).1) '' P)}, ?_, ?_⟩
  · intro n P hP
    obtain ⟨K, h1, h2, h3⟩ := hσ (Nat.unpair n).1 (Nat.unpair n).2 ((fun y => y (Nat.unpair n).1) '' P) (hP.image _)
    refine ⟨(fun y => y (Nat.unpair n).1) ⁻¹' K, h1.preimage (continuous_apply _), ?_, ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, h4⟩ := h2
      exact ⟨y, hy, h4⟩
    · filter_upwards [(near_image (continuous_apply (Nat.unpair n).1) P).eventually h3] with P' h4
      ext y
      constructor
      · rintro ⟨h5, h6⟩
        rw [h4] at h6
        exact ⟨h5, h6.2⟩
      · rintro ⟨h5, h6⟩
        refine ⟨h5, ?_⟩
        rw [h4]
        exact ⟨mem_image_of_mem _ h5, h6⟩
  · intro P hP hne hfr
    have h1 : ∀ j, ∃ p, ∀ U, IsOpen U → p ∈ U → ∃ n, (fun y : ∀ j, Y j => y j) '' P n ⊆ U := by
      intro j
      refine hs j (fun n => (fun y : ∀ j, Y j => y j) '' P n) (fun m n h => image_mono (hP h)) (fun n => (hne n).image _) fun i => ?_
      refine (hfr (Nat.pair j i)).mono fun n hn => ?_
      rintro _ ⟨y, hy, rfl⟩
      have h2 := (hn hy).2
      rw [Nat.unpair_pair] at h2
      exact h2
    choose p hp using h1
    refine ⟨p, fun U hU hpU => ?_⟩
    obtain ⟨I, u, h2, h3⟩ := isOpen_pi_iff.1 hU p hpU
    have h4 : ∀ j, ∃ n, j ∈ I → (fun y : ∀ j, Y j => y j) '' P n ⊆ u j := by
      intro j
      by_cases hj : j ∈ I
      · obtain ⟨n, hn⟩ := hp j (u j) (h2 j hj).1 (h2 j hj).2
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose N hN using h4
    refine ⟨I.sup N, fun y hy => h3 fun j hj => ?_⟩
    exact hN j hj (mem_image_of_mem _ (hP (Finset.le_sup hj) hy))

/-- closed subspaces -/
theorem HasScheme.of_isClosedEmbedding {Z : Type*} [TopologicalSpace Z] {e : Z → Y} (he : IsClosedEmbedding e)
    (hY : HasScheme Y) : HasScheme Z := by
  obtain ⟨σ, hσ, hs⟩ := hY
  refine ⟨fun i P => e ⁻¹' σ i (e '' P), ?_, ?_⟩
  · intro i P hP
    obtain ⟨K, h1, h2, h3⟩ := hσ i (e '' P) (hP.image _)
    refine ⟨e ⁻¹' K, h1.preimage he.continuous, ?_, ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, h4⟩ := h2
      exact ⟨y, hy, h4⟩
    · filter_upwards [(near_image he.continuous P).eventually h3] with P' h4
      rw [h4, preimage_inter, preimage_image_eq _ he.injective]
  · intro P hP hne hfr
    obtain ⟨p, hp⟩ := hs (fun n => e '' P n) (fun m n h => image_mono (hP h)) (fun n => (hne n).image _) fun i =>
      (hfr i).mono fun n hn => image_subset_iff.2 hn
    have h1 : p ∈ range e := by
      by_contra hcon
      obtain ⟨n, hn⟩ := hp (range e)ᶜ he.isClosed_range.isOpen_compl hcon
      obtain ⟨z, hz⟩ := hne n
      exact hn (mem_image_of_mem e hz) (mem_range_self z)
    obtain ⟨z, rfl⟩ := h1
    refine ⟨z, fun U hU hz => ?_⟩
    obtain ⟨V, hV, rfl⟩ := he.isInducing.isOpen_iff.1 hU
    obtain ⟨n, hn⟩ := hp V hV hz
    exact ⟨n, image_subset_iff.1 hn⟩

/-- discrete spaces -/
theorem hasScheme_of_discrete [DiscreteTopology Y] : HasScheme Y := by
  classical
  have hwf : WellFounded (WellOrderingRel : Y → Y → Prop) := WellOrderingRel.isWellOrder.wf
  have htri : ∀ y z : Y, ¬ WellOrderingRel y z → ¬ WellOrderingRel z y → y = z := fun y z h1 h2 =>
    ((trichotomous_of WellOrderingRel y z).resolve_left h1).resolve_right h2
  refine ⟨fun _ P => {y ∈ P | ∀ z ∈ P, ¬ WellOrderingRel z y}, fun _ P hP => ?_, fun P hP hne hfr => ?_⟩
  · have h1 : hwf.min P hP ∈ P := hwf.min_mem P hP
    have h2 : ∀ z ∈ P, ¬ WellOrderingRel z (hwf.min P hP) := fun z hz => hwf.not_lt_min P hz
    refine ⟨{hwf.min P hP}, isClopen_discrete _, ⟨_, h1, rfl⟩, ?_⟩
    filter_upwards [near_sub (isOpen_discrete P) (A := P) fun x hx => hx,
      near_meet (isOpen_discrete {hwf.min P hP}) ⟨_, h1, rfl⟩] with P' h3 ⟨w, h4, h5⟩
    obtain rfl : w = hwf.min P hP := h5
    ext y
    constructor
    · rintro ⟨h6, h7⟩
      exact ⟨h6, htri _ _ (h2 y (h3 y h6)) (h7 _ h4)⟩
    · rintro ⟨h6, h7⟩
      obtain rfl : y = hwf.min P hP := h7
      exact ⟨h6, fun z hz => h2 z (h3 z hz)⟩
  · obtain ⟨n, hn⟩ := (hfr 0).exists
    obtain ⟨p, hp⟩ := hne (n + 1)
    refine ⟨p, fun U _ hpU => ⟨n + 1, fun y hy => ?_⟩⟩
    rwa [htri y p ((hn hp).2 y (hn hy).1) ((hn hy).2 p (hn hp).1)]

end Schemes

end SelectionPowers

end SchemesPart

/-! ## The cuts on the space -/

section CutsPart

open Set Topology TopologicalSpace Ordinal Order Filter

namespace SelectionPowers

open SelectionDimension

section Letters

variable {L : List Ordinal.{0} → Set Ordinal.{0}} {lad : Ordinal.{0} → ℕ → Ordinal.{0}}
variable (hdisj : ∀ u v g, g ∈ L u → g ∈ L v → u = v) (hlimL : ∀ u g, g ∈ L u → IsSuccLimit g ∧ g < ω₁)

/-- `h` is critical at place `k` for `P`: the points of `P` with letter at most `h` at place `k` begin with the
node of `h` and have the code of `h` as next letter. -/
def Critical (P : Set (space L)) (k : ℕ) (h : Ordinal.{0}) : Prop :=
  ∃ u : List Ordinal.{0}, h ∈ L u ∧ u.length = k ∧ (∃ x ∈ P, x.1 k ≤ h) ∧
    ∀ x ∈ P, x.1 k ≤ h → pre x.1 k = u ∧ x.1 (k + 1) = code h k

/-- the delay at place `k` with the letter `h` must end at stage `m` -/
def Bad (lad : Ordinal.{0} → ℕ → Ordinal.{0}) (P : Set (space L)) (k m : ℕ) (h : Ordinal.{0}) : Prop :=
  (∃ x ∈ P, x.1 k ≤ lad h m) ∨ ∃ i, i < m ∧ k + 1 < i ∧ ∃ e, ¬ IsSuccLimit e ∧ e ∉ Cls k ∧ ∀ x ∈ P, x.1 k ≤ h → x.1 i = e

open Classical in
/-- the cut at place `k`, stage `m`: usually take the least letter -/
noncomputable def letterCut (lad : Ordinal.{0} → ℕ → Ordinal.{0}) (k m : ℕ) (P : Set (space L)) : Set (space L) :=
  if H : ∃ h, Critical P k h ∧ ¬ Bad lad P k m h then {x ∈ P | x.1 k ≤ H.choose} else {x ∈ P | ∀ y ∈ P, x.1 k ≤ y.1 k}

include hlimL in
theorem Critical.unique {P : Set (space L)} {k : ℕ} {h h' : Ordinal.{0}} (H : Critical P k h) (H' : Critical P k h') : h = h' := by
  obtain ⟨u, hu, -, ⟨x, hx, hxh⟩, hc⟩ := H
  obtain ⟨u', hu', -, ⟨x', hx', hxh'⟩, hc'⟩ := H'
  rcases le_total h h' with hle | hle
  · exact (code_inj (hlimL _ _ hu).1 (hlimL _ _ hu').1 ((hc x hx hxh).2.symm.trans (hc' x hx (hxh.trans hle)).2)).1
  · exact (code_inj (hlimL _ _ hu).1 (hlimL _ _ hu').1 ((hc x' hx' (hxh'.trans hle)).2.symm.trans (hc' x' hx' hxh').2)).1

include hlimL in
theorem letterCut_good {P : Set (space L)} {k m : ℕ} {h : Ordinal.{0}} (H : Critical P k h) (hb : ¬ Bad lad P k m h) :
    letterCut lad k m P = {x ∈ P | x.1 k ≤ h} := by
  have H' : ∃ h, Critical P k h ∧ ¬ Bad lad P k m h := ⟨h, H, hb⟩
  rw [letterCut, dite_eq_left H', H'.choose_spec.1.unique hlimL H]

include hlimL in
theorem letterCut_bad {P : Set (space L)} {k m : ℕ} {h : Ordinal.{0}} (H : Critical P k h) (hb : Bad lad P k m h) :
    letterCut lad k m P = {x ∈ P | ∀ y ∈ P, x.1 k ≤ y.1 k} := by
  rw [letterCut, dite_eq_right]
  rintro ⟨h', H', hb'⟩
  rw [H'.unique hlimL H] at hb'
  exact hb' hb

theorem letterCut_none {P : Set (space L)} {k m : ℕ} (H : ¬ ∃ h, Critical P k h) :
    letterCut lad k m P = {x ∈ P | ∀ y ∈ P, x.1 k ≤ y.1 k} := by
  rw [letterCut, dite_eq_right]
  rintro ⟨h', H', -⟩
  exact H ⟨h', H'⟩

theorem cls_of_limit (x : space L) {j i : ℕ} (hj : IsSuccLimit (x.1 j)) (h : j < i) :
    ∃ h₁, IsSuccLimit h₁ ∧ x.1 i = code h₁ j := (x.2.2 j hj).2.2 i h

theorem exists_least {P : Set (space L)} (hP : P.Nonempty) (k : ℕ) : ∃ x ∈ P, ∀ y ∈ P, x.1 k ≤ y.1 k := by
  obtain ⟨x, hx, h⟩ := (InvImage.wf (fun x : space L => x.1 k) (wellFounded_lt (α := Ordinal.{0}))).has_min P hP
  exact ⟨x, hx, fun y hy => not_lt.1 (h y hy)⟩

theorem open_ge (k : ℕ) {c : Ordinal.{0}} (hc : ¬ IsSuccLimit c) : IsOpen {x : space L | c ≤ x.1 k} := by
  have h1 : {x : space L | c ≤ x.1 k} = {x : space L | x.1 k = c} ∪ {x : space L | c < x.1 k} := by
    ext x
    exact ⟨fun h => (eq_or_lt_of_le h).imp Eq.symm id, fun h => h.elim (fun h => le_of_eq (Eq.symm h)) (fun (h : c < x.1 k) => h.le)⟩
  rw [h1]
  exact (clopen_eq k hc).2.union (open_lt k c)

/-- the least letter is stable if it is not a limit -/
theorem least_near {P : Set (space L)} {k : ℕ} {x₀ : space L} (hx₀ : x₀ ∈ P) (hmin : ∀ y ∈ P, x₀.1 k ≤ y.1 k)
    (hS : ¬ IsSuccLimit (x₀.1 k)) : ∀ᶠ P' in near P,
      {x ∈ P' | ∀ y ∈ P', x.1 k ≤ y.1 k} = P' ∩ {x : space L | x.1 k = x₀.1 k} := by
  filter_upwards [near_sub (open_ge k hS) hmin, near_meet (clopen_eq k hS).2 ⟨x₀, hx₀, rfl⟩] with P' h1 ⟨w, hw, hwc⟩
  ext x
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨h2, le_antisymm ((h3 w hw).trans_eq hwc) (h1 x h2)⟩
  · rintro ⟨h2, h3⟩
    exact ⟨h2, fun y hy => (le_of_eq h3).trans (h1 y hy)⟩

include hlimL in
theorem Critical.letters {P : Set (space L)} {k : ℕ} {h : Ordinal.{0}} (H : Critical P k h) {x : space L} (hx : x ∈ P)
    (hxh : x.1 k ≤ h) : ∀ j < k, ¬ IsSuccLimit (x.1 j) := by
  obtain ⟨u, hu, -, -, hc⟩ := H
  intro j hj hl
  obtain ⟨h₁, hh₁, h2⟩ := cls_of_limit x hl (hj.trans (Nat.lt_succ_self k))
  have := (code_inj hh₁ (hlimL _ _ hu).1 (h2.symm.trans (hc x hx hxh).2)).2
  omega

theorem clopen_pre_eq (x : space L) (k : ℕ) (h : ∀ j < k, ¬ IsSuccLimit (x.1 j)) :
    IsClopen {y : space L | pre y.1 k = pre x.1 k} := by
  have h1 := clopen_pre (L := L) id (pre x.1 k) (by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    exact h j (List.mem_range.1 hj))
  rw [pre_length] at h1
  exact h1

include hlimL in
theorem critical_near {P : Set (space L)} {k : ℕ} {h : Ordinal.{0}} (H : Critical P k h) :
    ∀ᶠ P' in near P, Critical P' k h := by
  have H' := H
  obtain ⟨u, hu, huk, ⟨x₁, hx₁, hx₁h⟩, hB⟩ := H
  have h1 : pre x₁.1 k = u := (hB x₁ hx₁ hx₁h).1
  have h2 := clopen_pre_eq x₁ k (H'.letters hlimL hx₁ hx₁h)
  rw [h1] at h2
  filter_upwards [near_sub ((open_lt k h).union (h2.2.inter (clopen_eq (k + 1) (code_not_limit h k)).2)) (A := P)
    (fun x hx => (lt_or_ge h (x.1 k)).imp id (hB x hx)), near_meet (clopen_le k h).2 ⟨x₁, hx₁, hx₁h⟩] with P' h3 h4
  exact ⟨u, hu, huk, h4, fun x hx hxh => (h3 x hx).resolve_left (not_lt.2 hxh)⟩

include hdisj hlimL in
/-- near a set without critical letter every critical letter gives the same result as the least letter -/
theorem near_critical {P : Set (space L)} {k : ℕ} (hc : ¬ ∃ h, Critical P k h) {x₀ : space L} (hx₀ : x₀ ∈ P)
    (hmin : ∀ y ∈ P, x₀.1 k ≤ y.1 k) (hS : ¬ IsSuccLimit (x₀.1 k)) :
    ∀ᶠ P' in near P, ∀ h, Critical P' k h → {x ∈ P' | x.1 k ≤ h} = P' ∩ {x : space L | x.1 k = x₀.1 k} := by
  have hge : ∀ᶠ P' in near P, ∀ h, Critical P' k h → x₀.1 k ≤ h := by
    filter_upwards [near_sub (open_ge k hS) hmin] with P' h1 h ⟨u, _, _, ⟨x, hx, hxh⟩, _⟩
    exact (h1 x hx).trans hxh
  by_cases c2 : ∃ x ∈ P, x.1 k = x₀.1 k ∧ ∃ j < k, IsSuccLimit (x.1 j)
  · -- a point with a limit letter before
    obtain ⟨x, hx, hxk, j, hj, hl⟩ := c2
    obtain ⟨h₁, hh₁, h2⟩ := cls_of_limit x hl (hj.trans (Nat.lt_succ_self k))
    filter_upwards [hge, near_meet ((clopen_eq k hS).2.inter (clopen_eq (k + 1) (code_not_limit h₁ j)).2) ⟨x, hx, hxk, h2⟩]
      with P' h3 ⟨y, hy, hyk, hy1⟩ h hh
    have h4 := h3 h hh
    obtain ⟨u, hu, -, -, hB⟩ := hh
    have h5 : code h₁ j = code h k := (Eq.symm hy1).trans (hB y hy ((le_of_eq hyk).trans h4)).2
    have := (code_inj hh₁ (hlimL _ _ hu).1 h5).2
    omega
  have c2' : ∀ x ∈ P, x.1 k = x₀.1 k → ∀ j < k, ¬ IsSuccLimit (x.1 j) := fun x hx hxk j hj hl => c2 ⟨x, hx, hxk, j, hj, hl⟩
  by_cases c1 : ∃ x ∈ P, x.1 k = x₀.1 k ∧ ¬ IsSuccLimit (x.1 (k + 1))
  · -- the letter after the least letter is not a limit
    obtain ⟨x, hx, hxk, hl⟩ := c1
    have h1 := clopen_pre_eq x k (c2' x hx hxk)
    have h2 := near_meet ((h1.2.inter (clopen_eq k hS).2).inter (clopen_eq (k + 1) hl).2) ⟨x, hx, ⟨rfl, hxk⟩, rfl⟩
    by_cases c3 : ∃ h, h ∈ L (pre x.1 k) ∧ code h k = x.1 (k + 1) ∧ x₀.1 k ≤ h
    · obtain ⟨h, hh, hcode, hxh⟩ := c3
      have h3 : ∃ y ∈ P, y.1 k ≤ h ∧ ¬ (pre y.1 k = pre x.1 k ∧ y.1 (k + 1) = x.1 (k + 1)) := by
        by_contra hcon
        push Not at hcon
        exact hc ⟨h, pre x.1 k, hh, pre_length _ _, ⟨x, hx, (le_of_eq hxk).trans hxh⟩, fun y hy hyh =>
          ⟨(hcon y hy hyh).1, (hcon y hy hyh).2.trans hcode.symm⟩⟩
      obtain ⟨y, hy, hyh, hy1⟩ := h3
      filter_upwards [hge, h2, near_meet ((clopen_le k h).2.inter (h1.inter (clopen_eq (k + 1) hl)).compl.2) ⟨y, hy, hyh, hy1⟩]
        with P' h4 ⟨z, hz, ⟨hz1, hz2⟩, hz3⟩ ⟨w, hw, hw1, hw2⟩ h' hh'
      have h5 := h4 h' hh'
      obtain ⟨u, hu, -, -, hB⟩ := hh'
      have h6 := hB z hz ((le_of_eq hz2).trans h5)
      have h7 : h' = h := (code_inj (hlimL _ _ hu).1 (hlimL _ _ hh).1 (h6.2.symm.trans (Eq.trans hz3 hcode.symm))).1
      subst h7
      have h8 := hB w hw hw1
      exact absurd ⟨h8.1.trans (h6.1.symm.trans hz1), h8.2.trans hcode⟩ hw2
    · filter_upwards [hge, h2] with P' h4 ⟨z, hz, ⟨hz1, hz2⟩, hz3⟩ h' hh'
      have h5 := h4 h' hh'
      obtain ⟨u, hu, -, -, hB⟩ := hh'
      have h6 := hB z hz ((le_of_eq hz2).trans h5)
      refine absurd ⟨h', ?_, h6.2.symm.trans hz3, h5⟩ c3
      have h7 : u = pre x.1 k := h6.1.symm.trans hz1
      rwa [← h7]
  · -- all points with the least letter have a limit as next letter
    push Not at c1
    have hl := c1 x₀ hx₀ rfl
    have hpre := clopen_pre_eq x₀ k (c2' x₀ hx₀ rfl)
    have hne : ∀ y : space L, y.1 k ≠ x₀.1 (k + 1) := by
      intro y hy
      have h1 := lim_mem y (i := k) (hy ▸ hl)
      rw [hy] at h1
      have h2 := congrArg List.length (hdisj _ _ _ h1 (lim_mem x₀ hl))
      rw [pre_length, pre_length] at h2
      omega
    by_cases c3 : ∃ y ∈ P, y.1 k ≤ x₀.1 (k + 1) ∧ ¬ (pre y.1 k = pre x₀.1 k ∧ y.1 k = x₀.1 k)
    · obtain ⟨y, hy, hyh, hy1⟩ := c3
      have hy2 : y.1 (k + 1) ≠ x₀.1 (k + 1) := by
        intro h1
        have h2 := lim_mem y (i := k + 1) (h1 ▸ hl)
        rw [h1] at h2
        have h3 := pre_eq_iff.1 (hdisj _ _ _ h2 (lim_mem x₀ hl))
        exact hy1 ⟨pre_eq_iff.2 fun i hi => h3 i (hi.trans (Nat.lt_succ_self k)), h3 k (Nat.lt_succ_self k)⟩
      obtain ⟨γ, hγ, h1, h2⟩ : ∃ γ < x₀.1 (k + 1), code (y.1 k) k ≤ γ ∧ (y.1 (k + 1) ≤ γ ∨ x₀.1 (k + 1) < y.1 (k + 1)) := by
        have h3 := code_lt hl (lt_of_le_of_ne hyh (hne y)) k
        rcases lt_or_gt_of_ne hy2 with h4 | h4
        · exact ⟨max (code (y.1 k) k) (y.1 (k + 1)), max_lt h3 h4, le_max_left _ _, Or.inl (le_max_right _ _)⟩
        · exact ⟨_, h3, le_rfl, Or.inr h4⟩
      filter_upwards [hge, near_meet ((clopen_eq k hS).2.inter ((open_lt (k + 1) γ).inter (clopen_le (k + 1) (x₀.1 (k + 1))).2))
          ⟨x₀, hx₀, rfl, hγ, le_refl (x₀.1 (k + 1))⟩,
        near_meet ((clopen_le k (y.1 k)).2.inter ((clopen_le (k + 1) γ).2.union (open_lt (k + 1) (x₀.1 (k + 1)))))
          ⟨y, hy, le_refl (y.1 k), h2⟩] with P' h3 ⟨z, hz, hz1, hz2, hz3⟩ ⟨w, hw, hw1, hw2⟩ h hh
      have h4 := h3 h hh
      obtain ⟨u, hu, -, -, hB⟩ := hh
      have h5 := (hB z hz ((le_of_eq hz1).trans h4)).2
      have h6 : y.1 k < h := by
        by_contra hcon
        have h7 := (code_mono (not_lt.1 hcon) k).trans h1
        rw [← h5] at h7
        exact absurd hz2 (not_lt.2 h7)
      have h7 := (hB w hw (le_trans hw1 h6.le)).2
      rw [← h5] at h7
      rcases hw2 with h8 | h8
      · have h9 : w.1 (k + 1) ≤ γ := h8
        rw [h7] at h9
        exact absurd hz2 (not_lt.2 h9)
      · have h9 : x₀.1 (k + 1) < w.1 (k + 1) := h8
        rw [h7] at h9
        exact absurd hz3 (not_le.2 h9)
    · push Not at c3
      filter_upwards [hge, near_sub ((open_lt k (x₀.1 (k + 1))).union (hpre.2.inter (clopen_eq k hS).2)) (A := P)
          (fun y hy => (lt_or_ge (x₀.1 (k + 1)) (y.1 k)).imp id (c3 y hy)),
        near_meet ((clopen_eq k hS).2.inter (clopen_le (k + 1) (x₀.1 (k + 1))).2) ⟨x₀, hx₀, rfl, le_refl (x₀.1 (k + 1))⟩]
        with P' h3 h4 ⟨z, hz, hz1, hz2⟩ h hh
      have h5 := h3 h hh
      obtain ⟨u, hu, -, -, hB⟩ := hh
      have h6 := (hB z hz ((le_of_eq hz1).trans h5)).2
      have h7 : h < x₀.1 (k + 1) := (lt_code h k).trans_le (h6 ▸ hz2)
      ext x
      constructor
      · rintro ⟨h8, h9⟩
        exact ⟨h8, ((h4 x h8).resolve_left (not_lt.2 (h9.trans h7.le))).2⟩
      · rintro ⟨h8, h9⟩
        exact ⟨h8, (le_of_eq h9).trans h5⟩

include hdisj hlimL in
theorem isCut_letterCut (hlad : ∀ g, IsSuccLimit g → g < ω₁ → ∀ n, lad g n < g) (k m : ℕ) : IsCut (letterCut (L := L) lad k m) := by
  intro P hP
  obtain ⟨x₀, hx₀, hmin⟩ := exists_least hP k
  by_cases hc : ∃ h, Critical P k h
  · obtain ⟨h, hh⟩ := hc
    have hnear := critical_near hlimL hh
    obtain ⟨u, hu, huk, ⟨x₁, hx₁, hx₁h⟩, hB⟩ := hh
    have hhl := hlimL _ _ hu
    have hx₀h : x₀.1 k ≤ h := (hmin x₁ hx₁).trans hx₁h
    by_cases hS : ∃ c, ¬ IsSuccLimit c ∧ ∀ x ∈ P, x.1 k ≤ h → x.1 k = c
    · obtain ⟨c, hcS, hconst⟩ := hS
      have hc0 : x₀.1 k = c := hconst x₀ hx₀ hx₀h
      have hch : c ≤ h := hc0 ▸ hx₀h
      refine ⟨{x | x.1 k = c}, clopen_eq k hcS, ⟨x₀, hx₀, hc0⟩, ?_⟩
      have hl := least_near hx₀ hmin (hc0 ▸ hcS)
      rw [hc0] at hl
      filter_upwards [hnear, hl, near_sub ((open_lt k h).union (clopen_eq k hcS).2) (A := P)
        (fun x hx => (lt_or_ge h (x.1 k)).imp id (fun h' => hconst x hx h'))] with P' h1 h4 h2
      have h3 : {x ∈ P' | x.1 k ≤ h} = P' ∩ {x | x.1 k = c} := by
        ext x
        constructor
        · rintro ⟨h4, h5⟩
          exact ⟨h4, (h2 x h4).resolve_left (not_lt.2 h5)⟩
        · rintro ⟨h4, h5⟩
          exact ⟨h4, (le_of_eq h5).trans hch⟩
      by_cases hb : Bad lad P' k m h
      · rw [letterCut_bad hlimL h1 hb, h4]
      · rw [letterCut_good hlimL h1 hb, h3]
    · by_cases hb : Bad lad P k m h
      · have hcS : ¬ IsSuccLimit (x₀.1 k) := by
          intro hl
          have h1 : x₀.1 k = h := (code_inj hl hhl.1 ((lim_code x₀ hl).symm.trans (hB x₀ hx₀ hx₀h).2)).1
          rcases hb with ⟨x, hx, h2⟩ | ⟨i, -, hi, e, -, he, h2⟩
          · have h3 := (hmin x hx).trans h2
            rw [h1] at h3
            exact absurd (hlad h hhl.1 hhl.2 m) (not_lt.2 h3)
          · obtain ⟨h₁, hh₁, h3⟩ := cls_of_limit x₀ hl (by omega : k < i)
            exact he (h2 x₀ hx₀ hx₀h ▸ ⟨x₀.2.1 i, h₁, hh₁, h3⟩)
        have hbn : ∀ᶠ P' in near P, Bad lad P' k m h := by
          rcases hb with ⟨x, hx, h2⟩ | ⟨i, him, hi, e, heS, he, h2⟩
          · filter_upwards [near_meet (clopen_le k (lad h m)).2 ⟨x, hx, h2⟩] with P' h3
            exact Or.inl h3
          · filter_upwards [near_sub ((open_lt k h).union (clopen_eq i heS).2) (A := P)
              fun x hx => (lt_or_ge h (x.1 k)).imp id (h2 x hx)] with P' h3
            exact Or.inr ⟨i, him, hi, e, heS, he, fun x hx hxh => (h3 x hx).resolve_left (not_lt.2 hxh)⟩
        refine ⟨{x | x.1 k = x₀.1 k}, clopen_eq k hcS, ⟨x₀, hx₀, rfl⟩, ?_⟩
        filter_upwards [hnear, hbn, least_near hx₀ hmin hcS] with P' h1 h2 h3
        rw [letterCut_bad hlimL h1 h2, h3]
      · have hbn : ∀ᶠ P' in near P, ¬ Bad lad P' k m h := by
          rw [Bad, not_or] at hb
          obtain ⟨h1, h2⟩ := hb
          push Not at h1 h2
          have h3 : ∀ᶠ P' in near P, ∀ i ∈ Iio m, k + 1 < i → ∀ e, ¬ IsSuccLimit e → e ∉ Cls k →
              ¬ ∀ x ∈ P', x.1 k ≤ h → x.1 i = e := by
            refine (Filter.eventually_all_finite (Set.finite_Iio m)).2 fun i hi => ?_
            by_cases hki : k + 1 < i
            swap
            · exact Eventually.of_forall fun P' h => absurd h hki
            by_cases ht : ∃ y ∈ P, ∃ z ∈ P, y.1 k ≤ h ∧ z.1 k ≤ h ∧ y.1 i < z.1 i
            · obtain ⟨y, hy, z, hz, hyh, hzh, hyz⟩ := ht
              filter_upwards [near_meet ((clopen_le k h).2.inter (clopen_le i (y.1 i)).2) ⟨y, hy, hyh, le_refl (y.1 i)⟩,
                near_meet ((clopen_le k h).2.inter (open_lt i (y.1 i))) ⟨z, hz, hzh, hyz⟩]
                with P' ⟨y', hy', h4, h5⟩ ⟨z', hz', h6, h7⟩ _ e _ _ h8
              have h9 : y'.1 i ≤ y.1 i := h5
              have h10 : y.1 i < z'.1 i := h7
              rw [h8 y' hy' h4] at h9
              rw [h8 z' hz' h6] at h10
              exact absurd h10 (not_lt.2 h9)
            · push Not at ht
              have h4 : ∀ x ∈ P, x.1 k ≤ h → x.1 i = x₀.1 i := fun x hx hxh =>
                le_antisymm (ht x₀ hx₀ x hx hx₀h hxh) (ht x hx x₀ hx₀ hxh hx₀h)
              by_cases hl : IsSuccLimit (x₀.1 i)
              · refine absurd ⟨x₀.1 k, fun h5 => ?_, fun x hx hxh => ?_⟩ hS
                · have := limit_unique x₀ h5 hl
                  omega
                · have h5 := h4 x hx hxh
                  have h6 := lim_mem x (i := i) (h5 ▸ hl)
                  rw [h5] at h6
                  exact pre_eq_iff.1 (hdisj _ _ _ h6 (lim_mem x₀ hl)) k (by omega)
              · have h5 : x₀.1 i ∈ Cls k := by
                  by_contra h5
                  obtain ⟨x, hx, hxh, h6⟩ := h2 i hi hki (x₀.1 i) hl h5
                  exact h6 (h4 x hx hxh)
                filter_upwards [near_meet ((clopen_le k h).2.inter (clopen_eq i hl).2) ⟨x₀, hx₀, hx₀h, rfl⟩]
                  with P' ⟨y', hy', h6, h7⟩ _ e _ he h8
                rw [← h8 y' hy' h6] at he
                have h9 : y'.1 i = x₀.1 i := h7
                rw [h9] at he
                exact he h5
          filter_upwards [near_sub (open_lt k (lad h m)) h1, h3] with P' h4 h5 h6
          rcases h6 with ⟨x, hx, h7⟩ | ⟨i, him, hki, e, heS, he, h7⟩
          · exact absurd (h4 x hx) (not_lt.2 h7)
          · exact h5 i him hki e heS he h7
        refine ⟨{x | x.1 k ≤ h}, clopen_le k h, ⟨x₁, hx₁, hx₁h⟩, ?_⟩
        filter_upwards [hnear, hbn] with P' h1 h2
        rw [letterCut_good hlimL h1 h2]
        rfl
  · have hcS : ¬ IsSuccLimit (x₀.1 k) := by
      intro hl
      refine hc ⟨x₀.1 k, pre x₀.1 k, lim_mem x₀ hl, pre_length _ _, ⟨x₀, hx₀, le_rfl⟩, fun x hx hxk => ?_⟩
      have h1 : x.1 k = x₀.1 k := le_antisymm hxk (hmin x hx)
      have hl' : IsSuccLimit (x.1 k) := h1 ▸ hl
      have h2 := lim_mem x hl'
      rw [h1] at h2
      exact ⟨hdisj _ _ _ h2 (lim_mem x₀ hl), by rw [lim_code x hl', h1]⟩
    refine ⟨{x | x.1 k = x₀.1 k}, clopen_eq k hcS, ⟨x₀, hx₀, rfl⟩, ?_⟩
    filter_upwards [least_near hx₀ hmin hcS, near_critical hdisj hlimL hc hx₀ hmin hcS] with P' h1 h2
    by_cases hc' : ∃ h, Critical P' k h
    · obtain ⟨h, hh⟩ := hc'
      by_cases hb : Bad lad P' k m h
      · rw [letterCut_bad hlimL hh hb, h1]
      · rw [letterCut_good hlimL hh hb, h2 h hh]
    · rw [letterCut_none hc', h1]

end Letters

end SelectionPowers

end CutsPart

/-! ## The cuts form a selection scheme -/

section ConvergencePart

open Set Topology TopologicalSpace Ordinal Order Filter

namespace SelectionPowers

open SelectionDimension

section Convergence

variable {L : List Ordinal.{0} → Set Ordinal.{0}} {lad : Ordinal.{0} → ℕ → Ordinal.{0}}
variable (hdisj : ∀ u v g, g ∈ L u → g ∈ L v → u = v) (hlimL : ∀ u g, g ∈ L u → IsSuccLimit g ∧ g < ω₁)
variable (hlad : ∀ g, IsSuccLimit g → g < ω₁ → Monotone (lad g) ∧ (∀ n, lad g n < g) ∧ ∀ a < g, ∃ n, a ≤ lad g n)

include hlimL in
theorem letterCut_cases (P : Set (space L)) (k m : ℕ) :
    (∃ h, Critical P k h ∧ ¬ Bad lad P k m h ∧ letterCut lad k m P = {x ∈ P | x.1 k ≤ h}) ∨
      letterCut lad k m P = {x ∈ P | ∀ y ∈ P, x.1 k ≤ y.1 k} := by
  by_cases H : ∃ h, Critical P k h ∧ ¬ Bad lad P k m h
  · obtain ⟨h, h1, h2⟩ := H
    exact Or.inl ⟨h, h1, h2, letterCut_good hlimL h1 h2⟩
  · right
    rw [letterCut, dite_eq_right H]

/-- the letter at place `k` is the same for all points of `P` -/
def Settled (P : Set (space L)) (k : ℕ) : Prop := ∀ x ∈ P, ∀ y ∈ P, x.1 k = y.1 k

theorem Settled.mono {P Q : Set (space L)} {k : ℕ} (h : Settled P k) (hQ : Q ⊆ P) : Settled Q k :=
  fun x hx y hy => h x (hQ hx) y (hQ hy)

theorem settled_least (P : Set (space L)) (k : ℕ) : Settled {x ∈ P | ∀ y ∈ P, x.1 k ≤ y.1 k} k :=
  fun _ hx _ hy => le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1)

/-- all letters are settled: the sets converge to a point -/
theorem converge_of_settled {P : ℕ → Set (space L)} (hP : Antitone P) (hne : ∀ n, (P n).Nonempty)
    (hs : ∀ k, ∃ t, Settled (P t) k) : ∃ p, ∀ U, IsOpen U → p ∈ U → ∃ n, P n ⊆ U := by
  choose t ht using hs
  choose y hy using hne
  let p : ℕ → Ordinal.{0} := fun k => (y (t k)).1 k
  have h1 : ∀ k n, t k ≤ n → ∀ x ∈ P n, x.1 k = p k := fun k n hn x hx => ht k x (hP hn hx) _ (hy _)
  have h2 : ∀ N, ∃ n, ∀ x ∈ P n, ∀ k < N, x.1 k = p k := by
    intro N
    refine ⟨(Finset.range N).sup t, fun x hx k hk => h1 k _ (Finset.le_sup (Finset.mem_range.2 hk)) x hx⟩
  have hp : p ∈ space L := by
    refine ⟨fun k => (y (t k)).2.1 k, fun k hk => ?_⟩
    have h3 : ∀ j, k < j → ∃ x : space L, (∀ i < j + 1, x.1 i = p i) := by
      intro j _
      obtain ⟨n, hn⟩ := h2 (j + 1)
      exact ⟨y n, fun i hi => hn (y n) (hy n) i hi⟩
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · obtain ⟨x, hx⟩ := h3 (k + 1) (Nat.lt_succ_self k)
      have h4 := lim_mem x (i := k) (by rw [hx k (by omega)]; exact hk)
      rw [hx k (by omega)] at h4
      rwa [pre_eq_iff.2 fun i hi => hx i (by omega)] at h4
    · obtain ⟨x, hx⟩ := h3 (k + 1) (Nat.lt_succ_self k)
      have h4 := lim_code x (i := k) (by rw [hx k (by omega)]; exact hk)
      rwa [hx k (by omega), hx (k + 1) (by omega)] at h4
    · obtain ⟨x, hx⟩ := h3 j hj
      obtain ⟨h₁, hh₁, h4⟩ := cls_of_limit x (j := k) (by rw [hx k (by omega)]; exact hk) hj
      rw [hx j (by omega)] at h4
      exact ⟨h₁, hh₁, h4⟩
  refine ⟨⟨p, hp⟩, fun U hU hpU => ?_⟩
  obtain ⟨N, hN⟩ := exists_pre_subset hU hpU
  obtain ⟨n, hn⟩ := h2 N
  exact ⟨n, fun x hx => hN x (pre_eq_iff.2 (hn x hx))⟩

include hdisj hlimL hlad in
/-- The cuts at all places shrink sets to points. -/
theorem shrinks_letterCut : Shrinks fun n : ℕ => letterCut (L := L) lad (Nat.unpair n).1 (Nat.unpair n).2 := by
  classical
  intro P hP hne hfr
  have hfr' : ∀ k m, ∃ᶠ t in atTop, P (t + 1) ⊆ letterCut lad k m (P t) := by
    intro k m
    have := hfr (Nat.pair k m)
    simpa only [Nat.unpair_pair] using this
  by_cases hall : ∀ k, ∃ t, Settled (P t) k
  · exact converge_of_settled hP hne hall
  push Not at hall
  obtain ⟨k, hk⟩ := hall
  -- the letter at place `k` is delayed for ever
  have hcrit : ∀ m N, ∃ t ≥ N, ∃ h, Critical (P t) k h ∧ ¬ Bad lad (P t) k m h ∧ P (t + 1) ⊆ {x ∈ P t | x.1 k ≤ h} := by
    intro m N
    obtain ⟨t, ht, h1⟩ := frequently_atTop.1 (hfr' k m) N
    rcases letterCut_cases (lad := lad) hlimL (P t) k m with ⟨h, h2, h3, h4⟩ | h2
    · exact ⟨t, ht, h, h2, h3, h4 ▸ h1⟩
    · exact absurd ((settled_least (P t) k).mono (h2 ▸ h1)) (hk (t + 1))
  obtain ⟨t₀, -, h, ⟨u, hu, huk, hex, hB⟩, -, hsub⟩ := hcrit 0 0
  have hh := hlimL _ _ hu
  have hl := hlad h hh.1 hh.2
  have hP0 : ∀ x ∈ P (t₀ + 1), pre x.1 k = u ∧ x.1 k ≤ h ∧ x.1 (k + 1) = code h k := fun x hx =>
    ⟨(hB x (hsub hx).1 (hsub hx).2).1, (hsub hx).2, (hB x (hsub hx).1 (hsub hx).2).2⟩
  have hgood : ∀ m N, ∃ t ≥ N, Critical (P t) k h ∧ ¬ Bad lad (P t) k m h ∧ t₀ + 1 ≤ t := by
    intro m N
    obtain ⟨t, ht, h', h1, h2, h3⟩ := hcrit m (max N (t₀ + 1))
    have h4 : h' = h := by
      obtain ⟨x, hx⟩ := hne (t + 1)
      have h5 := h1
      obtain ⟨u', hu', -, -, hB'⟩ := h5
      have h6 := (hB' x (h3 hx).1 (h3 hx).2).2
      have h7 := (hP0 x (hP ((le_max_right _ _).trans ht) (h3 hx).1)).2.2
      exact (code_inj (hlimL _ _ hu').1 hh.1 (h6.symm.trans h7)).1
    subst h4
    exact ⟨t, (le_max_left _ _).trans ht, h1, h2, (le_max_right _ _).trans ht⟩
  -- all other letters are settled, with values of the right kind
  have hset : ∀ i, k + 1 < i → ∃ e ∈ Cls k, ∃ t, ∀ x ∈ P t, x.1 i = e := by
    intro i hi
    obtain ⟨t, -, h1⟩ := frequently_atTop.1 (hfr' i 0) 0
    have h2 : Settled (P (t + 1)) i := by
      rcases letterCut_cases (lad := lad) hlimL (P t) i 0 with ⟨h', ⟨u', -, -, -, hB'⟩, -, h4⟩ | h2
      · refine absurd ?_ (hk (t + 1))
        intro x hx y hy
        rw [h4] at h1
        have h5 := (hB' x (h1 hx).1 (h1 hx).2).1.trans (hB' y (h1 hy).1 (h1 hy).2).1.symm
        exact pre_eq_iff.1 h5 k (by omega)
      · exact (settled_least (P t) i).mono (h2 ▸ h1)
    obtain ⟨x₀, hx₀⟩ := hne (t + 1)
    have hS : ¬ IsSuccLimit (x₀.1 i) := by
      intro hl'
      refine hk (t + 1) ?_
      have h3 : ∀ x ∈ P (t + 1), x.1 k = x₀.1 k := by
        intro x hx
        have h4 := h2 x hx x₀ hx₀
        have h5 := lim_mem x (i := i) (h4 ▸ hl')
        rw [h4] at h5
        exact pre_eq_iff.1 (hdisj _ _ _ h5 (lim_mem x₀ hl')) k (by omega)
      exact fun x hx y hy => (h3 x hx).trans (h3 y hy).symm
    refine ⟨x₀.1 i, ?_, t + 1, fun x hx => h2 x hx x₀ hx₀⟩
    by_contra hcon
    obtain ⟨s, hs, -, h4, -⟩ := hgood (i + 1) (t + 1)
    exact h4 (Or.inr ⟨i, Nat.lt_succ_self i, hi, x₀.1 i, hS, hcon, fun x hx _ => h2 x (hP hs hx) x₀ hx₀⟩)
  have hset' : ∀ j, ∃ e ∈ Cls k, (j = 0 → e = code h k) ∧ ∃ t, ∀ x ∈ P t, x.1 (k + 1 + j) = e := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨code h k, ⟨add_nat_lt_omega1 hh.2 _, h, hh.1, rfl⟩, fun _ => rfl, t₀ + 1, fun x hx => (hP0 x hx).2.2⟩
    · obtain ⟨e, he, t, ht⟩ := hset (k + 1 + j) (by omega)
      exact ⟨e, he, fun h => absurd h (by omega), t, ht⟩
  choose e heC he0 T hT using hset'
  obtain ⟨x₁, hx₁⟩ := hne (t₀ + 1)
  have hx₁u := (hP0 x₁ hx₁).1
  have huok : ∀ a ∈ u, Ok a := by
    intro a ha
    rw [← hx₁u] at ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    exact ⟨x₁.2.1 j, Critical.letters hlimL ⟨u, hu, huk, hex, hB⟩ (hsub hx₁).1 (hsub hx₁).2 j (List.mem_range.1 hj)⟩
  have hpmem : app u (cons h e) ∈ space L :=
    exceptional_mem huok hu hh.2 (by rw [he0 0 rfl, huk]; rfl) fun j => by rw [huk]; exact heC j
  have hpk : app u (cons h e) k = h := by
    have := app_add u (cons h e) 0
    rw [huk] at this
    exact this
  have hpj : ∀ j, app u (cons h e) (k + 1 + j) = e j := by
    intro j
    have := app_add u (cons h e) (j + 1)
    rw [huk] at this
    rw [show k + 1 + j = k + (j + 1) by omega]
    exact this
  have hpi : ∀ i < k, app u (cons h e) i = x₁.1 i := by
    intro i hi
    have h1 : pre (app u (cons h e)) k = pre x₁.1 k := by
      have := pre_app_self u (cons h e)
      rw [huk] at this
      rw [this, hx₁u]
    exact pre_eq_iff.1 h1 i hi
  refine ⟨⟨_, hpmem⟩, fun U hU hpU => ?_⟩
  have hpk' : (⟨app u (cons h e), hpmem⟩ : space L).1 k = h := hpk
  obtain ⟨M, hM⟩ := exists_zone_subset (lad := lad) hU hpU (k := k) (by rw [hpk']; exact hh.1)
    (by rw [hpk']; exact hl.2) (by rw [hpk']; exact hl.1)
  rw [hpk'] at hM
  obtain ⟨t, ht, -, hb, ht0⟩ := hgood M ((Finset.range M).sup T)
  rw [Bad, not_or] at hb
  have h1 := hb.1
  push Not at h1
  refine ⟨t, fun y hy => hM y (fun i hi hik => ?_) (h1 y hy) (hP0 y (hP ht0 hy)).2.1⟩
  rcases lt_or_gt_of_ne hik with h2 | h2
  · refine Eq.trans ?_ (hpi i h2).symm
    exact pre_eq_iff.1 ((hP0 y (hP ht0 hy)).1.trans hx₁u.symm) i h2
  · obtain ⟨j, rfl⟩ : ∃ j, i = k + 1 + j := ⟨i - (k + 1), by omega⟩
    refine Eq.trans ?_ (hpj j).symm
    exact hT j y (hP ((Finset.le_sup (f := T) (Finset.mem_range.2 (by omega : j < M))).trans ht) hy)

include hdisj hlimL in
/-- The space has a selection scheme. -/
theorem hasScheme_space : HasScheme (space L) := by
  obtain ⟨lad, hlad⟩ := exists_ladder
  exact ⟨_, fun n => isCut_letterCut hdisj hlimL (fun g h1 h2 => (hlad g h1 h2).2.1) _ _, shrinks_letterCut hdisj hlimL hlad⟩

end Convergence

end SelectionPowers

end ConvergencePart

/-! ## Powers of spaces with many isolated points are homogeneous -/

section HomogPart

open Set Topology Filter

namespace SelectionPowers

/-! ### The calculus of homeomorphic sums and products -/

/-- The two spaces are homeomorphic. -/
abbrev Homeo (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] : Prop := Nonempty (A ≃ₜ B)

section Calculus

variable {A B C D Q R : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace D] [TopologicalSpace Q] [TopologicalSpace R]

theorem Homeo.refl (A : Type*) [TopologicalSpace A] : Homeo A A := ⟨Homeomorph.refl A⟩

theorem Homeo.symm (h : Homeo A B) : Homeo B A := h.elim fun e => ⟨e.symm⟩

theorem Homeo.trans (h : Homeo A B) (h' : Homeo B C) : Homeo A C :=
  h.elim fun e => h'.elim fun e' => ⟨e.trans e'⟩

theorem Homeo.sum (h : Homeo A B) (h' : Homeo C D) : Homeo (A ⊕ C) (B ⊕ D) :=
  h.elim fun e => h'.elim fun e' => ⟨e.sumCongr e'⟩

theorem Homeo.prod (h : Homeo A B) (h' : Homeo C D) : Homeo (A × C) (B × D) :=
  h.elim fun e => h'.elim fun e' => ⟨e.prodCongr e'⟩

/-- Exchange the last two summands. -/
theorem Homeo.sum_right_comm : Homeo ((A ⊕ B) ⊕ C) ((A ⊕ C) ⊕ B) :=
  Homeo.trans ⟨Homeomorph.sumAssoc A B C⟩
    (Homeo.trans (Homeo.sum (Homeo.refl A) ⟨Homeomorph.sumComm B C⟩)
      ⟨(Homeomorph.sumAssoc A C B).symm⟩)

/-- `ℕ × (A ⊕ B) ≅ (ℕ × A) ⊕ (ℕ × B)`. -/
theorem Homeo.nat_sum : Homeo (ℕ × (A ⊕ B)) ((ℕ × A) ⊕ (ℕ × B)) :=
  ⟨Homeomorph.prodSumDistrib⟩

/-- One more copy of `A` does not change `ℕ × A`. -/
theorem Homeo.nat_add_one : Homeo ((ℕ × A) ⊕ A) (ℕ × A) := by
  have h1 : Homeo A (PUnit.{1} × A) := ⟨(Homeomorph.punitProd A).symm⟩
  have h2 : Homeo (ℕ ⊕ PUnit.{1}) ℕ := ⟨Homeomorph.ofDiscrete Equiv.natSumPUnitEquivNat⟩
  exact Homeo.trans (Homeo.sum (Homeo.refl _) h1)
    (Homeo.trans ⟨Homeomorph.sumProdDistrib.symm⟩ (Homeo.prod h2 (Homeo.refl A)))

/-- If `A ≅ Q ⊕ R`, then `ℕ × A` absorbs one more copy of the part `R`. -/
theorem Homeo.absorb (h : Homeo A (Q ⊕ R)) : Homeo ((ℕ × A) ⊕ R) (ℕ × A) := by
  have h1 : Homeo (ℕ × A) ((ℕ × Q) ⊕ (ℕ × R)) :=
    Homeo.trans (Homeo.prod (Homeo.refl ℕ) h) Homeo.nat_sum
  refine Homeo.trans (Homeo.sum h1 (Homeo.refl R)) ?_
  refine Homeo.trans ⟨Homeomorph.sumAssoc _ _ _⟩ ?_
  exact Homeo.trans (Homeo.sum (Homeo.refl _) Homeo.nat_add_one) h1.symm

end Calculus

section Split

variable {Y : Type*} [TopologicalSpace Y]

/-- A union of two disjoint open sets is their sum. -/
theorem homeo_union {A B S : Set Y} (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B)
    (hS : A ∪ B = S) : Homeo S (A ⊕ B) := by
  have hinj : Function.Injective (Sum.elim (Subtype.val : A → Y) (Subtype.val : B → Y)) :=
    Subtype.val_injective.sumElim Subtype.val_injective
      fun x y hxy => disjoint_left.mp hd x.2 (hxy ▸ y.2)
  have he : IsOpenEmbedding (Sum.elim (Subtype.val : A → Y) (Subtype.val : B → Y)) :=
    hA.isOpenEmbedding_subtypeVal.sumElim hB.isOpenEmbedding_subtypeVal hinj
  have hr : range (Sum.elim (Subtype.val : A → Y) (Subtype.val : B → Y)) = S := by
    rw [Sum.elim_range, Subtype.range_coe, Subtype.range_coe, hS]
  exact ⟨(he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

/-- A space is the sum of a clopen set and its complement. -/
theorem homeo_compl {A : Set Y} (hA : IsClopen A) : Homeo Y (A ⊕ (Aᶜ : Set Y)) :=
  Homeo.trans ⟨(Homeomorph.Set.univ Y).symm⟩
    (homeo_union hA.isOpen hA.compl.isOpen disjoint_compl_right (union_compl_self A))

end Split

/-! ### Step 1: cylinders with isolated coordinates -/

section Power

variable {X : Type*} [TopologicalSpace X]

/-- `P ≅ X × P` for `P = ℕ → X`: split off the first coordinate. -/
theorem homeo_cons : Homeo (ℕ → X) (X × (ℕ → X)) :=
  ⟨{ toFun := fun f => (f 0, fun n => f (n + 1))
     invFun := fun p n => Nat.casesOn n p.1 p.2
     left_inv := fun f => by funext n; cases n <;> rfl
     right_inv := fun p => rfl
     continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun n => continuous_apply (n + 1))
     continuous_invFun := by
       refine continuous_pi fun n => ?_
       cases n with
       | zero => exact continuous_fst
       | succ n => exact (continuous_apply n).comp continuous_snd }⟩

/-- The sequences whose first `n` coordinates are those of `y`. -/
def cyl (y : ℕ → X) (n : ℕ) : Set (ℕ → X) := {z | ∀ i < n, z i = y i}

/-- A cylinder is homeomorphic to the whole power: drop the first `n` coordinates. -/
theorem homeo_cyl (y : ℕ → X) (n : ℕ) : Homeo (cyl y n) (ℕ → X) :=
  ⟨{ toFun := fun z k => z.1 (n + k)
     invFun := fun z => ⟨fun k => if k < n then y k else z (k - n), fun i hi => by simp [hi]⟩
     left_inv := by
       intro z
       ext k
       by_cases hk : k < n
       · simp [hk, z.2 k hk]
       · simp [hk, Nat.add_sub_cancel' (not_lt.mp hk)]
     right_inv := by
       intro z
       funext k
       simp
     continuous_toFun := continuous_pi fun k => (continuous_apply _).comp continuous_subtype_val
     continuous_invFun := by
       refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
       by_cases hk : k < n
       · simp only [hk, ite_true]
         exact continuous_const
       · simp only [hk, ite_false]
         exact continuous_apply _ }⟩

/-- A cylinder over isolated points is clopen. -/
theorem isClopen_cyl [T1Space X] {y : ℕ → X} (hy : ∀ i, IsOpen ({y i} : Set X)) (n : ℕ) :
    IsClopen (cyl y n) := by
  have h : cyl y n = ⋂ i ∈ Finset.range n, (fun z : ℕ → X => z i) ⁻¹' {y i} := by
    ext z
    simp [cyl]
  rw [h]
  exact isClopen_biInter_finset fun i _ =>
    IsClopen.preimage ⟨isClosed_singleton, hy i⟩ (continuous_apply i)

/-- Every neighbourhood of `y` contains a cylinder around `y`. -/
theorem exists_cyl_subset {y : ℕ → X} {W : Set (ℕ → X)} (hW : IsOpen W) (hy : y ∈ W) :
    ∃ n, cyl y n ⊆ W := by
  obtain ⟨I, v, hv, hvW⟩ := isOpen_pi_iff.mp hW y hy
  obtain ⟨n, hn⟩ := I.exists_nat_subset_range
  refine ⟨n, fun z hz => hvW fun i hi => ?_⟩
  rw [hz i (Finset.mem_range.mp (hn hi))]
  exact (hv i hi).2

/-! ### Step 2: `P ≅ ℕ × P` -/

/-- An infinite closed set of isolated points splits off a copy of `ℕ`. -/
theorem homeo_nat_sum (s : ℕ → X) (hs : Function.Injective s) (hso : ∀ n, IsOpen ({s n} : Set X))
    (hsc : IsClosed (range s)) : Homeo X (ℕ ⊕ ((range s)ᶜ : Set X)) := by
  have hemb : IsOpenEmbedding s := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology hs ?_
    intro U _
    rw [← biUnion_of_singleton U, image_iUnion₂]
    exact isOpen_biUnion fun n _ => by rw [image_singleton]; exact hso n
  exact Homeo.trans (homeo_compl ⟨hsc, hemb.isOpen_range⟩)
    (Homeo.sum ⟨hemb.isEmbedding.toHomeomorph.symm⟩ (Homeo.refl _))

/-- `P ≅ ℕ × P`. -/
theorem homeo_nat_prod (s : ℕ → X) (hs : Function.Injective s) (hso : ∀ n, IsOpen ({s n} : Set X))
    (hsc : IsClosed (range s)) : Homeo (ℕ → X) (ℕ × (ℕ → X)) := by
  have h : Homeo (ℕ → X) ((ℕ × (ℕ → X)) ⊕ (((range s)ᶜ : Set X) × (ℕ → X))) :=
    Homeo.trans homeo_cons (Homeo.trans (Homeo.prod (homeo_nat_sum s hs hso hsc) (Homeo.refl _))
      ⟨Homeomorph.sumProdDistrib⟩)
  exact Homeo.trans h (Homeo.absorb h)

/-! ### Step 3: nonempty clopen sets are homeomorphic to `P` -/

/-- Every nonempty clopen subset of `P` is homeomorphic to `P`. -/
theorem homeo_of_isClopen [T1Space X] (hd : Dense {x : X | IsOpen ({x} : Set X)})
    (hP : Homeo (ℕ → X) (ℕ × (ℕ → X))) {C : Set (ℕ → X)} (hC : IsClopen C) (hne : C.Nonempty) :
    Homeo C (ℕ → X) := by
  have hdP : Dense (univ.pi fun _ : ℕ => {x : X | IsOpen ({x} : Set X)}) :=
    dense_pi _ fun _ _ => hd
  obtain ⟨y, hyC, hy⟩ := hdP.inter_open_nonempty C hC.isOpen hne
  have hy' : ∀ i, IsOpen ({y i} : Set X) := fun i => hy i (mem_univ i)
  obtain ⟨n, hn⟩ := exists_cyl_subset hC.isOpen hyC
  have hQ : IsClopen (cyl y n) := isClopen_cyl hy' n
  have h1 : Homeo C (cyl y n ⊕ (C \ cyl y n : Set (ℕ → X))) :=
    homeo_union hQ.isOpen (hC.diff hQ).isOpen disjoint_sdiff_self_right (union_sdiff_cancel hn)
  have h2 : Homeo (ℕ × (ℕ → X)) ((ℕ × C) ⊕ (ℕ × (Cᶜ : Set (ℕ → X)))) :=
    Homeo.trans (Homeo.prod (Homeo.refl ℕ) (homeo_compl hC)) Homeo.nat_sum
  have h3 : Homeo (cyl y n) ((ℕ × C) ⊕ (ℕ × (Cᶜ : Set (ℕ → X)))) :=
    Homeo.trans (homeo_cyl y n) (Homeo.trans hP h2)
  have h4 : Homeo C ((ℕ × C) ⊕ (ℕ × (Cᶜ : Set (ℕ → X)))) :=
    Homeo.trans h1 (Homeo.trans (Homeo.sum h3 (Homeo.refl _))
      (Homeo.trans Homeo.sum_right_comm (Homeo.sum (Homeo.absorb h1) (Homeo.refl _))))
  exact Homeo.trans h4 (Homeo.trans h2.symm hP.symm)

/-- The power has a base of clopen sets. -/
theorem exists_isClopen_pow [ZeroDimensionalSpace X] (a : ℕ → X) (W : Set (ℕ → X)) (hW : IsOpen W)
    (ha : a ∈ W) : ∃ V : Set (ℕ → X), IsClopen V ∧ a ∈ V ∧ V ⊆ W := by
  obtain ⟨I, v, hv, hvW⟩ := isOpen_pi_iff.mp hW a ha
  choose! u hu using fun (i : ℕ) (hi : i ∈ I) =>
    exists_isClopen_mem_of_isOpen (hv i hi).1 (hv i hi).2
  exact ⟨(I : Set ℕ).pi u, ⟨isClosed_set_pi fun i hi => (hu i hi).1.isClosed,
    isOpen_set_pi I.finite_toSet fun i hi => (hu i hi).1.isOpen⟩, fun i hi => (hu i hi).2.1,
    fun z hz => hvW fun i hi => (hu i hi).2.2 (hz i hi)⟩

/-- The power has no isolated point. -/
theorem exists_ne_pow {p q : X} (hpq : p ≠ q) (a : ℕ → X) (W : Set (ℕ → X)) (hW : IsOpen W)
    (ha : a ∈ W) : ∃ y ∈ W, y ≠ a := by
  obtain ⟨n, hn⟩ := exists_cyl_subset hW ha
  obtain ⟨x, hx⟩ : ∃ x, x ≠ a n := by
    by_cases h : p = a n
    · exact ⟨q, fun h' => hpq (h.trans h'.symm)⟩
    · exact ⟨p, h⟩
  refine ⟨Function.update a n x, hn fun i hi => Function.update_of_ne hi.ne _ _, fun h => hx ?_⟩
  rw [← congrFun h n, Function.update_self]

end Power

/-! ### Step 4: gluing along shrinking clopen neighbourhoods -/

section Glue

/-- A strictly decreasing sequence of clopen sets which is a neighbourhood base at `a` and starts
with the whole space. -/
structure ShrinkSeq {Y : Type*} [TopologicalSpace Y] (a : Y) (A : ℕ → Set Y) : Prop where
  zero : A 0 = univ
  clopen : ∀ n, IsClopen (A n)
  mem : ∀ n, a ∈ A n
  anti : Antitone A
  nonempty : ∀ n, (A n \ A (n + 1)).Nonempty
  basis : ∀ V ∈ 𝓝 a, ∃ n, A n ⊆ V

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Such sequences exist in a first countable `T₁` space with a base of clopen sets and without
isolated points. -/
theorem exists_shrink [T1Space Y] [FirstCountableTopology Y]
    (hclo : ∀ (a : Y) (W : Set Y), IsOpen W → a ∈ W → ∃ V : Set Y, IsClopen V ∧ a ∈ V ∧ V ⊆ W)
    (hiso : ∀ (a : Y) (W : Set Y), IsOpen W → a ∈ W → ∃ y ∈ W, y ≠ a) (a : Y) :
    ∃ A : ℕ → Set Y, ShrinkSeq a A := by
  obtain ⟨U, hU, hUb⟩ := (nhds_basis_opens a).exists_antitone_subbasis
  have step : ∀ (n : ℕ) (S : {S : Set Y // IsClopen S ∧ a ∈ S}),
      ∃ S' : {S : Set Y // IsClopen S ∧ a ∈ S}, S'.1 ⊆ S.1 ∩ U n ∧ (S.1 \ S'.1).Nonempty := by
    intro n S
    have ho : IsOpen (S.1 ∩ U n) := S.2.1.isOpen.inter (hU n).2
    have hm : a ∈ S.1 ∩ U n := ⟨S.2.2, (hU n).1⟩
    obtain ⟨y, hy, hya⟩ := hiso a _ ho hm
    obtain ⟨V, hV, haV, hVs⟩ := hclo a ((S.1 ∩ U n) \ {y}) (ho.sdiff isClosed_singleton)
      ⟨hm, fun h => hya (mem_singleton_iff.mp h).symm⟩
    exact ⟨⟨V, hV, haV⟩, fun z hz => (hVs hz).1, y, hy.1, fun h => (hVs h).2 rfl⟩
  choose f hf hf' using step
  let A : ℕ → {S : Set Y // IsClopen S ∧ a ∈ S} := fun n =>
    Nat.rec ⟨univ, isClopen_univ, mem_univ a⟩ (fun n S => f n S) n
  refine ⟨fun n => (A n).1, rfl, fun n => (A n).2.1, fun n => (A n).2.2,
    antitone_nat_of_succ_le fun n => ?_, fun n => ?_, fun V hV => ?_⟩
  · exact fun z hz => (hf n (A n) hz).1
  · exact hf' n (A n)
  · obtain ⟨n, -, hn⟩ := hUb.1.mem_iff.mp hV
    exact ⟨n + 1, fun z hz => hn (hf n (A n) hz).2⟩

omit [TopologicalSpace Y] in
/-- The differences of consecutive members of a decreasing sequence are disjoint. -/
theorem level_unique {A : ℕ → Set Y} (hA : Antitone A) {x : Y} {m n : ℕ}
    (hm : x ∈ A m \ A (m + 1)) (hn : x ∈ A n \ A (n + 1)) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · exact absurd (hA (Nat.succ_le_of_lt h) hn.1) hm.2
  · exact h
  · exact absurd (hA (Nat.succ_le_of_lt h) hm.1) hn.2

/-- Every point other than `a` lies in one of the differences. -/
theorem ShrinkSeq.exists_level [T1Space Y] {a : Y} {A : ℕ → Set Y} (h : ShrinkSeq a A) {x : Y}
    (hx : x ≠ a) : ∃ n, x ∈ A n \ A (n + 1) := by
  by_contra hc
  push Not at hc
  have hall : ∀ n, x ∈ A n := by
    intro n
    induction n with
    | zero => rw [h.zero]; exact mem_univ x
    | succ n ih => exact not_not.mp fun hn => hc n ⟨ih, hn⟩
  obtain ⟨n, hn⟩ := h.basis {x}ᶜ (isOpen_compl_singleton.mem_nhds hx.symm)
  exact hn (hall n) rfl

open Classical in
/-- The maps `φ n` on the differences `A n \ A (n + 1)`, glued together; all other points go
to `b`. -/
noncomputable def glue (A : ℕ → Set Y) (φ : ∀ n, (A n \ A (n + 1) : Set Y) → Z) (b : Z) (x : Y) :
    Z :=
  if h : ∃ n, x ∈ A n \ A (n + 1) then φ h.choose ⟨x, h.choose_spec⟩ else b

omit [TopologicalSpace Y] [TopologicalSpace Z] in
/-- On the difference `A n \ A (n + 1)` the glued map is `φ n`. -/
theorem glue_of_mem {A : ℕ → Set Y} (hA : Antitone A) (φ : ∀ n, (A n \ A (n + 1) : Set Y) → Z)
    (b : Z) {x : Y} {n : ℕ} (hx : x ∈ A n \ A (n + 1)) : glue A φ b x = φ n ⟨x, hx⟩ := by
  have key : ∀ (m : ℕ) (hm : x ∈ A m \ A (m + 1)), φ m ⟨x, hm⟩ = φ n ⟨x, hx⟩ := by
    intro m hm
    obtain rfl := level_unique hA hm hx
    rfl
  have h : ∃ n, x ∈ A n \ A (n + 1) := ⟨n, hx⟩
  unfold glue
  rw [dite_eq_left h]
  exact key _ _

omit [TopologicalSpace Z] in
/-- The glued map sends `a` to `b`. -/
theorem glue_point {a : Y} {A : ℕ → Set Y} (hA : ShrinkSeq a A)
    (φ : ∀ n, (A n \ A (n + 1) : Set Y) → Z) (b : Z) : glue A φ b a = b := by
  have h : ¬ ∃ n, a ∈ A n \ A (n + 1) := fun ⟨n, hn⟩ => hn.2 (hA.mem (n + 1))
  unfold glue
  rw [dite_eq_right h]

/-- The glued map is continuous. -/
theorem continuous_glue [T1Space Y] {a : Y} {b : Z} {A : ℕ → Set Y} {B : ℕ → Set Z}
    (hA : ShrinkSeq a A) (hB : ShrinkSeq b B) (φ : ∀ n, (A n \ A (n + 1) : Set Y) → Z)
    (hφ : ∀ n, Continuous (φ n)) (hmaps : ∀ n x, φ n x ∈ B n) : Continuous (glue A φ b) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = a
  · subst hx
    intro V hV
    rw [glue_point hA] at hV
    obtain ⟨n, hn⟩ := hB.basis V hV
    refine mem_map.mpr (mem_of_superset ((hA.clopen n).isOpen.mem_nhds (hA.mem n))
      fun y hy => hn ?_)
    by_cases hyx : y = x
    · rw [hyx, glue_point hA]
      exact hB.mem n
    · obtain ⟨m, hm⟩ := hA.exists_level hyx
      rw [glue_of_mem hA.anti φ b hm]
      have hnm : n ≤ m := by
        by_contra hlt
        exact hm.2 (hA.anti (Nat.succ_le_of_lt (not_le.mp hlt)) hy)
      exact hB.anti hnm (hmaps m _)
  · obtain ⟨m, hm⟩ := hA.exists_level hx
    have ho : IsOpen (A m \ A (m + 1)) := ((hA.clopen m).diff (hA.clopen (m + 1))).isOpen
    have hc : ContinuousOn (glue A φ b) (A m \ A (m + 1)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : (A m \ A (m + 1)).domRestrict (glue A φ b) = φ m := by
        funext y
        exact glue_of_mem hA.anti φ b y.2
      rw [he]
      exact hφ m
    exact hc.continuousAt (ho.mem_nhds hm)

/-- The map glued from the inverse homeomorphisms is a left inverse. -/
theorem glue_glue [T1Space Y] {a : Y} {b : Z} {A : ℕ → Set Y} {B : ℕ → Set Z} (hA : ShrinkSeq a A)
    (hB : ShrinkSeq b B) (φ : ∀ n, (A n \ A (n + 1) : Set Y) → (B n \ B (n + 1) : Set Z))
    (ψ : ∀ n, (B n \ B (n + 1) : Set Z) → (A n \ A (n + 1) : Set Y))
    (hψ : ∀ n x, ψ n (φ n x) = x) (x : Y) :
    glue B (fun n z => (ψ n z : Y)) a (glue A (fun n y => (φ n y : Z)) b x) = x := by
  by_cases hx : x = a
  · rw [hx, glue_point hA, glue_point hB]
  · obtain ⟨m, hm⟩ := hA.exists_level hx
    rw [glue_of_mem hA.anti _ b hm, glue_of_mem hB.anti _ a (φ m ⟨x, hm⟩).2]
    exact congrArg Subtype.val (hψ m ⟨x, hm⟩)

/-- Homeomorphisms between the differences give a homeomorphism that maps `a` to `b`. -/
theorem exists_homeomorph_of_shrink [T1Space Y] [T1Space Z] {a : Y} {b : Z} {A : ℕ → Set Y}
    {B : ℕ → Set Z} (hA : ShrinkSeq a A) (hB : ShrinkSeq b B)
    (φ : ∀ n, (A n \ A (n + 1) : Set Y) ≃ₜ (B n \ B (n + 1) : Set Z)) :
    ∃ h : Y ≃ₜ Z, h a = b :=
  ⟨{ toFun := glue A (fun n y => (φ n y : Z)) b
     invFun := glue B (fun n z => ((φ n).symm z : Y)) a
     left_inv := glue_glue hA hB (fun n => φ n) (fun n => (φ n).symm)
       fun n x => (φ n).symm_apply_apply x
     right_inv := glue_glue hB hA (fun n => (φ n).symm) (fun n => φ n)
       fun n x => (φ n).apply_symm_apply x
     continuous_toFun := continuous_glue hA hB _
       (fun n => continuous_subtype_val.comp (φ n).continuous) fun n x => (φ n x).2.1
     continuous_invFun := continuous_glue hB hA _
       (fun n => continuous_subtype_val.comp (φ n).symm.continuous) fun n x => ((φ n).symm x).2.1 },
    glue_point hA (fun n y => (φ n y : Z)) b⟩

end Glue

/-! ### The theorem -/

/-- Let `X` be a Hausdorff, first countable space with a base of clopen sets, whose isolated points
are dense and which contains an infinite closed set of isolated points. Then `ℕ → X` is
homogeneous. -/
theorem homogeneous_pow {X : Type*} [TopologicalSpace X] [T2Space X] [FirstCountableTopology X]
    [ZeroDimensionalSpace X] (hd : Dense {x : X | IsOpen ({x} : Set X)}) (s : ℕ → X)
    (hs : Function.Injective s) (hso : ∀ n, IsOpen ({s n} : Set X))
    (hsc : IsClosed (Set.range s)) (a b : ℕ → X) : ∃ h : (ℕ → X) ≃ₜ (ℕ → X), h a = b := by
  have hP : Homeo (ℕ → X) (ℕ × (ℕ → X)) := homeo_nat_prod s hs hso hsc
  have h01 : s 0 ≠ s 1 := fun h => zero_ne_one (hs h)
  obtain ⟨A, hA⟩ := exists_shrink exists_isClopen_pow (exists_ne_pow h01) a
  obtain ⟨B, hB⟩ := exists_shrink exists_isClopen_pow (exists_ne_pow h01) b
  have hφ : ∀ n, Homeo (A n \ A (n + 1) : Set (ℕ → X)) (B n \ B (n + 1) : Set (ℕ → X)) := fun n =>
    Homeo.trans (homeo_of_isClopen hd hP ((hA.clopen n).diff (hA.clopen (n + 1))) (hA.nonempty n))
      (homeo_of_isClopen hd hP ((hB.clopen n).diff (hB.clopen (n + 1))) (hB.nonempty n)).symm
  exact exists_homeomorph_of_shrink hA hB fun n => (hφ n).some

end SelectionPowers

end HomogPart

/-! ## Subspaces of ordered spaces -/

section LotsPart

open Set Filter Topology

namespace SelectionPowers

section Good

variable {Y : Type*} [TopologicalSpace Y]

/-- `G` is good for `A` and `B`: some clopen set contains `A ∩ G` and misses `B`. -/
def Good (A B G : Set Y) : Prop := ∃ C, IsClopen C ∧ A ∩ G ⊆ C ∧ Disjoint C B

lemma Good.mono {A B G G' : Set Y} (h : Good A B G) (hG : G' ⊆ G) : Good A B G' := by
  obtain ⟨C, hC, hAC, hCB⟩ := h
  exact ⟨C, hC, (inter_subset_inter_right A hG).trans hAC, hCB⟩

lemma Good.union {A B G G' : Set Y} (h : Good A B G) (h' : Good A B G') : Good A B (G ∪ G') := by
  obtain ⟨C, hC, hAC, hCB⟩ := h
  obtain ⟨C', hC', hAC', hCB'⟩ := h'
  refine ⟨C ∪ C', hC.union hC', ?_, disjoint_union_left.2 ⟨hCB, hCB'⟩⟩
  rw [inter_union_distrib_left]
  exact union_subset_union hAC hAC'

/-- If a clopen set `G` is split into good pieces by a locally constant function, then `G` is good. -/
lemma good_of_fibers {ι : Type*} {A B G : Set Y} (hG : IsClopen G) (f : Y → ι)
    (hf : ∀ y ∈ G, ∀ᶠ y' in 𝓝 y, f y' = f y)
    (h : ∀ y ∈ G, Good A B {y' | y' ∈ G ∧ f y' = f y}) : Good A B G := by
  have h' : ∀ i, Good A B {y' | y' ∈ G ∧ f y' = i} := by
    intro i
    by_cases hi : ∃ y ∈ G, f y = i
    · obtain ⟨y, hy, rfl⟩ := hi
      exact h y hy
    · refine ⟨∅, isClopen_empty, ?_, empty_disjoint _⟩
      rintro x ⟨_, hx⟩
      exact hi ⟨x, hx.1, hx.2⟩
  choose C hC hAC hCB using h'
  refine ⟨{y | y ∈ G ∧ y ∈ C (f y)}, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    by_cases hyG : y ∈ G
    · have hyC : y ∉ C (f y) := fun h => hy ⟨hyG, h⟩
      filter_upwards [hf y hyG, (hC (f y)).compl.isOpen.mem_nhds hyC] with y' h1 h2 h3
      exact h2 (h1 ▸ h3.2)
    · filter_upwards [hG.compl.isOpen.mem_nhds hyG] with y' h1 h2
      exact h1 h2.1
  · rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyG, hyC⟩
    filter_upwards [hf y hyG, (hC (f y)).isOpen.mem_nhds hyC, hG.isOpen.mem_nhds hyG]
      with y' h1 h2 h3
    refine ⟨h3, ?_⟩
    rw [h1]
    exact h2
  · rintro y ⟨hyA, hyG⟩
    exact ⟨hyG, hAC (f y) ⟨hyA, hyG, rfl⟩⟩
  · rw [Set.disjoint_left]
    rintro y ⟨_, hy⟩ hyB
    exact Set.disjoint_left.1 (hCB (f y)) hy hyB

end Good

section Order

variable {Y Z : Type*} [TopologicalSpace Y] [LinearOrder Z] [TopologicalSpace Z] [OrderTopology Z]

/-- The cuts at the points of a closed set are locally constant outside this set. -/
lemma eventually_cuts {F : Set Z} (hF : IsClosed F) {z : Z} (hz : z ∉ F) :
    ∀ᶠ z' in 𝓝 z, ∀ q ∈ F, (q < z' ↔ q < z) := by
  filter_upwards [ordConnectedComponent_mem_nhds.2 (hF.isOpen_compl.mem_nhds hz)] with z' hz' q hq
  have h : q ∉ uIcc z z' := fun h => hz' h hq
  constructor
  · intro h1
    by_contra h2
    exact h (mem_uIcc.2 (Or.inl ⟨not_lt.1 h2, h1.le⟩))
  · intro h1
    by_contra h2
    exact h (mem_uIcc.2 (Or.inr ⟨not_lt.1 h2, h1.le⟩))

/-- A set `K` has a locally constant function whose fibres in `K` are bounded above in `K`. -/
lemma exists_bounded_partition {e₀ : Y → Z} (he₀ : Continuous e₀) {e : ℕ → Y → Z}
    (hF : ∀ n y, e₀ y ∉ closure (range (e n))) (hd : ∀ n y y', e n y ≠ e₀ y')
    (hl : ∀ y, Tendsto (fun n => e n y) atTop (𝓝 (e₀ y))) (K : Set Y) :
    ∃ g : Y → ℕ × Set Z, (∀ w ∈ K, ∀ᶠ w' in 𝓝 w, g w' = g w) ∧
      ∀ w ∈ K, ∃ m ∈ K, ∀ w' ∈ K, g w' = g w → e₀ w' ≤ e₀ m := by
  classical
  by_cases hK : ∃ m ∈ K, ∀ w ∈ K, e₀ w ≤ e₀ m
  · obtain ⟨m, hm, hmK⟩ := hK
    exact ⟨fun _ => (0, ∅), fun _ _ => Eventually.of_forall fun _ => rfl,
      fun _ _ => ⟨m, hm, fun w' hw' _ => hmK w' hw'⟩⟩
  push Not at hK
  -- `P w n`: some point of `range (e n)` is above `w` and below a point of `K`
  let P : Y → ℕ → Prop := fun w n => ∃ q ∈ range (e n), e₀ w < q ∧ ∃ m ∈ K, q < e₀ m
  have hP : ∀ w ∈ K, ∃ n, P w n := by
    intro w hw
    obtain ⟨w', hw', h1⟩ := hK w hw
    obtain ⟨w'', hw'', h2⟩ := hK w' hw'
    obtain ⟨n, hn1, hn2⟩ := ((hl w').eventually (Ioo_mem_nhds h1 h2)).exists
    exact ⟨n, e n w', mem_range_self w', hn1, w'', hw'', hn2⟩
  let N : Y → ℕ := fun w => sInf {n | P w n}
  have hN : ∀ w n, P w n → P w (N w) := fun w n h => Nat.sInf_mem (s := {n | P w n}) ⟨n, h⟩
  have hN' : ∀ w n, P w n → N w ≤ n := fun w n h => Nat.sInf_le (s := {n | P w n}) h
  refine ⟨fun w => (N w, {q | q ∈ range (e (N w)) ∧ q < e₀ w}), ?_, ?_⟩
  · intro w hw
    have h1 : ∀ᶠ w' in 𝓝 w, ∀ n ∈ Iic (N w), ∀ q ∈ range (e n), (q < e₀ w' ↔ q < e₀ w) := by
      rw [eventually_all_finite (finite_Iic (N w))]
      intro n _
      filter_upwards [(he₀.tendsto w).eventually (eventually_cuts isClosed_closure (hF n w))] with w' hw' q hq
      exact hw' q (subset_closure hq)
    filter_upwards [h1] with w' hw'
    have h2 : ∀ n ≤ N w, (P w' n ↔ P w n) := by
      intro n hn
      have h3 : ∀ q ∈ range (e n), (e₀ w' < q ↔ e₀ w < q) := by
        rintro q ⟨y, rfl⟩
        have h4 := hw' n hn _ (mem_range_self y)
        rw [← not_iff_not, not_lt, not_lt, (hd n y w').le_iff_lt, (hd n y w).le_iff_lt]
        exact h4
      constructor
      · rintro ⟨q, hq, h5, h6⟩
        exact ⟨q, hq, (h3 q hq).1 h5, h6⟩
      · rintro ⟨q, hq, h5, h6⟩
        exact ⟨q, hq, (h3 q hq).2 h5, h6⟩
    obtain ⟨n, hn⟩ := hP w hw
    have h3 : P w' (N w) := (h2 _ le_rfl).2 (hN w n hn)
    have h4 : N w' ≤ N w := hN' w' _ h3
    have h5 : N w' = N w := le_antisymm h4 (hN' w _ ((h2 _ h4).1 (hN w' _ h3)))
    simp only [h5, Prod.mk.injEq, true_and]
    ext q
    exact and_congr_right fun hq => hw' (N w) (mem_Iic.2 le_rfl) q hq
  · intro w hw
    obtain ⟨n, hn⟩ := hP w hw
    obtain ⟨q, hq, h1, m, hm, h2⟩ := hN w n hn
    refine ⟨m, hm, fun w' _ h => ?_⟩
    have h3 : N w' = N w := congrArg Prod.fst h
    have h4 : {q | q ∈ range (e (N w')) ∧ q < e₀ w'} = {q | q ∈ range (e (N w)) ∧ q < e₀ w} :=
      congrArg Prod.snd h
    by_contra h5
    have h6 : q ∈ {q | q ∈ range (e (N w')) ∧ q < e₀ w'} := ⟨h3 ▸ hq, h2.trans (not_le.1 h5)⟩
    rw [h4] at h6
    exact lt_asymm h1 h6.2

/-- Every point has a clopen neighbourhood whose part to the right is inside a given neighbourhood. -/
lemma exists_clopen_right {e₀ : Y → Z} (he₀ : IsEmbedding e₀) {e : ℕ → Y → Z}
    (hd : ∀ n y y', e n y ≠ e₀ y') (hl : ∀ y, Tendsto (fun n => e n y) atTop (𝓝 (e₀ y)))
    {y : Y} {U : Set Y} (hU : U ∈ 𝓝 y) :
    ∃ R, IsClopen R ∧ y ∈ R ∧ ∀ y' ∈ R, e₀ y ≤ e₀ y' → y' ∈ U := by
  rw [he₀.isInducing.nhds_eq_comap, mem_comap] at hU
  obtain ⟨O, hO, hOU⟩ := hU
  by_cases hy : ∃ y₁, e₀ y < e₀ y₁
  · obtain ⟨y₁, hy₁⟩ := hy
    obtain ⟨u, hu, huO⟩ := exists_Ico_subset_of_mem_nhds hO ⟨_, hy₁⟩
    by_cases h : ∃ n y', e₀ y < e n y' ∧ e n y' < u
    · obtain ⟨n, y', h1, h2⟩ := h
      refine ⟨{x | e₀ x < e n y'}, ⟨?_, isOpen_lt he₀.continuous continuous_const⟩, h1,
        fun x hx hyx => hOU (huO ⟨hyx, hx.trans h2⟩)⟩
      have : {x | e₀ x < e n y'} = {x | e₀ x ≤ e n y'} := by
        ext x
        exact ((hd n y' x).symm.le_iff_lt).symm
      rw [this]
      exact isClosed_le he₀.continuous continuous_const
    · push Not at h
      refine ⟨{x | e₀ x < u}, ⟨?_, isOpen_lt he₀.continuous continuous_const⟩, hu,
        fun x hx hyx => hOU (huO ⟨hyx, hx⟩)⟩
      have : {x | e₀ x < u} = {x | e₀ x ≤ e₀ y} := by
        ext x
        refine ⟨fun hx => ?_, fun hx => lt_of_le_of_lt hx hu⟩
        by_contra hxy
        obtain ⟨n, h1, h2⟩ := ((hl x).eventually (Ioo_mem_nhds (not_le.1 hxy) hx)).exists
        exact absurd h2 (not_lt.2 (h n x h1))
      rw [this]
      exact isClosed_le he₀.continuous continuous_const
  · push Not at hy
    refine ⟨univ, isClopen_univ, mem_univ y, fun x _ hyx => ?_⟩
    rw [he₀.injective (le_antisymm (hy x) hyx)]
    exact hOU (mem_preimage.2 (mem_of_mem_nhds hO))

/-- The space `Y` has a base of clopen sets. -/
lemma exists_clopen_subset {e₀ : Y → Z} (he₀ : IsEmbedding e₀) {e : ℕ → Y → Z}
    (hd : ∀ n y y', e n y ≠ e₀ y') (hl : ∀ y, Tendsto (fun n => e n y) atTop (𝓝 (e₀ y)))
    {y : Y} {U : Set Y} (hU : U ∈ 𝓝 y) : ∃ R, IsClopen R ∧ y ∈ R ∧ R ⊆ U := by
  obtain ⟨R, hR, hyR, hRU⟩ := exists_clopen_right he₀ hd hl hU
  obtain ⟨L, hL, hyL, hLU⟩ := exists_clopen_right (Z := Zᵒᵈ) (e₀ := e₀) he₀ (e := e) hd hl hU
  refine ⟨R ∩ L, hR.inter hL, ⟨hyR, hyL⟩, fun x hx => ?_⟩
  rcases le_total (e₀ y) (e₀ x) with h | h
  · exact hRU x hx.1 h
  · exact hLU x hx.2 h

end Order

/-- If a space `Y` is embedded in an ordered space and is there the pointwise limit of maps whose images are separated
from `Y`, then `Y` is strongly zero-dimensional. -/
theorem stronglyZeroDimensional_of_order {Y Z : Type*} [TopologicalSpace Y] [LinearOrder Z] [TopologicalSpace Z] [OrderTopology Z]
    (e₀ : Y → Z) (he₀ : Topology.IsEmbedding e₀) (e : ℕ → Y → Z) (hF : ∀ n y, e₀ y ∉ closure (Set.range (e n)))
    (hl : ∀ y, Filter.Tendsto (fun n => e n y) Filter.atTop (nhds (e₀ y))) : StronglyZeroDimensional Y := by
  have hd : ∀ n y y', e n y ≠ e₀ y' := fun n y y' h => hF n y' (h ▸ subset_closure (mem_range_self y))
  intro A B hA hB hAB
  -- every point has a good neighbourhood
  have h1 : ∀ y, ∃ O ∈ 𝓝 (e₀ y), Good A B (e₀ ⁻¹' O) := by
    intro y
    by_cases hy : y ∈ A
    · obtain ⟨C, hC, hyC, hCB⟩ := exists_clopen_subset he₀ hd hl
        (hB.isOpen_compl.mem_nhds (Set.disjoint_left.1 hAB hy))
      have h2 : C ∈ 𝓝 y := hC.isOpen.mem_nhds hyC
      rw [he₀.isInducing.nhds_eq_comap, mem_comap] at h2
      obtain ⟨O, hO, hOC⟩ := h2
      exact ⟨O, hO, C, hC, inter_subset_right.trans hOC, Set.disjoint_left.2 fun x hx => hCB hx⟩
    · have h2 : Aᶜ ∈ 𝓝 y := hA.isOpen_compl.mem_nhds hy
      rw [he₀.isInducing.nhds_eq_comap, mem_comap] at h2
      obtain ⟨O, hO, hOA⟩ := h2
      exact ⟨O, hO, ∅, isClopen_empty, fun x hx => hOA hx.2 hx.1, empty_disjoint _⟩
  -- the relation "the interval between `y` and `y'` is good"
  let r : Y → Y → Prop := fun y y' => Good A B (e₀ ⁻¹' uIcc (e₀ y) (e₀ y'))
  have hr_symm : ∀ {y y'}, r y y' → r y' y := by
    intro y y' h
    change Good A B (e₀ ⁻¹' uIcc (e₀ y') (e₀ y))
    rw [uIcc_comm]
    exact h
  have hr_trans : ∀ {y y' y''}, r y y' → r y' y'' → r y y'' := by
    intro y y' y'' h h'
    refine (h.union h').mono ?_
    rw [← preimage_union]
    exact preimage_mono uIcc_subset_uIcc_union_uIcc
  have hr_nhds : ∀ y, ∀ᶠ y' in 𝓝 y, r y y' := by
    intro y
    obtain ⟨O, hO, hOg⟩ := h1 y
    filter_upwards [(he₀.continuous.tendsto y).eventually (ordConnectedComponent_mem_nhds.2 hO)]
      with y' hy'
    exact hOg.mono (preimage_mono hy')
  have hr_refl : ∀ y, r y y := fun y => (hr_nhds y).self_of_nhds
  -- every class is clopen
  have hclopen : ∀ y, IsClopen {w | r y w} := by
    intro y
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro w hw
      filter_upwards [hr_nhds w] with w' hw' h
      exact hw (hr_trans h (hr_symm hw'))
    · rw [isOpen_iff_mem_nhds]
      intro w hw
      filter_upwards [hr_nhds w] with w' hw'
      exact hr_trans hw hw'
  -- every class is good
  have hgood : ∀ y, Good A B {w | r y w} := by
    intro y
    obtain ⟨g, hg, hgb⟩ := exists_bounded_partition he₀.continuous hF hd hl {w | r y w}
    obtain ⟨g', hg', hgb'⟩ := exists_bounded_partition (Z := Zᵒᵈ) (e₀ := e₀) he₀.continuous
      (e := e) hF hd hl {w | r y w}
    refine good_of_fibers (hclopen y) (fun w => (g w, g' w)) ?_ ?_
    · intro w hw
      filter_upwards [hg w hw, hg' w hw] with w' h2 h3
      rw [h2, h3]
    · intro w hw
      obtain ⟨m, hm, hmb⟩ := hgb w hw
      obtain ⟨m', hm', hmb'⟩ := hgb' w hw
      have h2 : r m' m := hr_trans (hr_symm hm') hm
      refine Good.mono h2 ?_
      rintro w' ⟨hw', h3⟩
      have h4 : g w' = g w := congrArg Prod.fst h3
      have h5 : g' w' = g' w := congrArg Prod.snd h3
      exact mem_uIcc.2 (Or.inl ⟨hmb' w' hw' h5, hmb w' hw' h4⟩)
  -- the classes form a partition of `Y`
  have huniv : Good A B (univ : Set Y) := by
    have hiff : ∀ y y', {w | r y' w} = {w | r y w} ↔ r y y' := by
      intro y y'
      constructor
      · intro h
        have h2 : y' ∈ {w | r y' w} := hr_refl y'
        rw [h] at h2
        exact h2
      · intro h
        ext w
        exact ⟨fun hw => hr_trans h hw, fun hw => hr_trans (hr_symm h) hw⟩
    refine good_of_fibers isClopen_univ (fun y => {w | r y w}) ?_ ?_
    · intro y _
      filter_upwards [hr_nhds y] with y' hy'
      exact (hiff y y').2 hy'
    · intro y _
      refine (hgood y).mono ?_
      rintro y' ⟨_, hy'⟩
      exact (hiff y y').1 hy'
  obtain ⟨C, hC, hAC, hCB⟩ := huniv
  exact ⟨C, hC, fun x hx => hAC ⟨hx, mem_univ x⟩, hCB⟩

end SelectionPowers

end LotsPart

/-! ## A closed subspace with many isolated points -/

section SubspacePart

open Set Topology TopologicalSpace Ordinal Order Filter

namespace SelectionPowers

open SelectionDimension

section Homogeneous

variable (L : List Ordinal.{0} → Set Ordinal.{0})

/-- the closed set of the sequences in which the letter `0` is followed only by `0` -/
def zeroSet : Set (space L) := {x | ∀ i, x.1 i = 0 → x.1 (i + 1) = 0}

/-- the closed subspace of the sequences in which the letter `0` is followed only by `0` -/
abbrev ZeroSpace : Type 1 := zeroSet L

/-- the letters of a point -/
def ltr (x : ZeroSpace L) : ℕ → Ordinal.{0} := x.1.1

variable {L}

theorem ltr_zero (x : ZeroSpace L) {i : ℕ} (h : ltr L x i = 0) : ∀ j, i ≤ j → ltr L x j = 0 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact x.2 j ih

theorem isClosedEmbedding_val : IsClosedEmbedding (Subtype.val : ZeroSpace L → space L) := by
  refine IsClosed.isClosedEmbedding_subtypeVal (s := zeroSet L) ?_
  have h1 : zeroSet L = ⋂ i, ({x : space L | x.1 i = 0}ᶜ ∪ {x : space L | x.1 (i + 1) = 0}) := by
    ext x
    simp only [zeroSet, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [h1]
  exact isClosed_iInter fun i => (clopen_eq i ok_zero.2).compl.1.union (clopen_eq (i + 1) ok_zero.2).1

theorem ltr_injective : Function.Injective (ltr L) := fun _ _ h => Subtype.ext (Subtype.ext h)

theorem clopen_ltr_eq (i : ℕ) {a : Ordinal.{0}} (ha : ¬ IsSuccLimit a) : IsClopen {x : ZeroSpace L | ltr L x i = a} :=
  (clopen_eq (L := L) i ha).preimage isClosedEmbedding_val.continuous

theorem clopen_ltr_le (i : ℕ) (a : Ordinal.{0}) : IsClopen {x : ZeroSpace L | ltr L x i ≤ a} :=
  (clopen_le (L := L) i a).preimage isClosedEmbedding_val.continuous

instance : IsCompletelyMetrizableSpace (ZeroSpace L) :=
  have := isCompletelyMetrizableSpace_space L
  isClosedEmbedding_val.IsCompletelyMetrizableSpace

/-- subspaces of spaces with a base of clopen sets have a base of clopen sets -/
theorem zeroDimensional_of_isInducing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ZeroDimensionalSpace Y] {e : X → Y}
    (he : IsInducing e) : ZeroDimensionalSpace X := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis (u := {s | IsClopen s}) (fun s hs => hs) ?_
  refine isTopologicalBasis_of_isOpen_of_nhds (fun s hs => hs.2) fun x U hx hU => ?_
  obtain ⟨W, hW, rfl⟩ := he.isOpen_iff.1 hU
  obtain ⟨V, hV, hxV, hVU⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open (a := e x) (u := W) hx hW
  exact ⟨e ⁻¹' V, IsClopen.preimage hV he.continuous, hxV, fun y hy => hVU hy⟩

instance : ZeroDimensionalSpace (ZeroSpace L) :=
  have := zeroDimensional_space L
  zeroDimensional_of_isInducing isClosedEmbedding_val.isInducing

theorem limit_ne_zero {a : Ordinal.{0}} (h : IsSuccLimit a) : a ≠ 0 := fun h0 => ok_zero.2 (h0 ▸ h)

/-- ordinary points with the letter `0` followed by `0` only -/
def mk (x : ℕ → Ordinal.{0}) (hx : ∀ i, Ok (x i)) (h0 : ∀ i, x i = 0 → x (i + 1) = 0) : ZeroSpace L :=
  ⟨⟨x, ordinary_mem hx⟩, h0⟩

/-- if the letter `0` occurs in a point without limit letters, then the point is isolated -/
theorem isolated_of_zero (x : ZeroSpace L) (hx : ∀ i, Ok (ltr L x i)) {n : ℕ} (h : ltr L x n = 0) : IsOpen ({x} : Set (ZeroSpace L)) := by
  have h1 : ({x} : Set (ZeroSpace L)) = ⋂ i ∈ Finset.range (n + 1), {y : ZeroSpace L | ltr L y i = ltr L x i} := by
    ext y
    simp only [mem_singleton_iff, mem_iInter, mem_ofPred_eq, Finset.mem_range]
    refine ⟨fun h2 i _ => by rw [h2], fun h2 => ltr_injective (funext fun i => ?_)⟩
    rcases Nat.lt_or_ge i (n + 1) with h3 | h3
    · exact h2 i h3
    · rw [ltr_zero x h i (by omega), ltr_zero y ((h2 n (Nat.lt_succ_self n)).trans h) i (by omega)]
  rw [h1]
  exact isOpen_biInter_finset fun i _ => (clopen_ltr_eq i (hx i).2).2

/-- every nonempty open set contains a point without limit letters -/
theorem exists_ordinary {U : Set (space L)} (hU : IsOpen U) (x : ZeroSpace L) (hx : x.1 ∈ U) :
    ∃ y : ZeroSpace L, y.1 ∈ U ∧ ∀ i, Ok (ltr L y i) := by
  by_cases h : ∃ k, IsSuccLimit (x.1.1 k)
  swap
  · push Not at h
    exact ⟨x, hx, fun i => ⟨x.1.2.1 i, h i⟩⟩
  obtain ⟨k, hk⟩ := h
  obtain ⟨lad, hlad⟩ := exists_ladder
  have hl := hlad _ hk (x.1.2.1 k)
  obtain ⟨M, hM⟩ := exists_zone_subset (lad := lad) hU hx hk hl.2 hl.1
  let c := Order.succ (lad (x.1.1 k) M)
  have hc : c < x.1.1 k := hk.succ_lt (hl.2.1 M)
  have hc1 : ¬ IsSuccLimit c := fun h => h.isSuccPrelimit.succ_ne _ rfl
  have hc0 : c ≠ 0 := (Order.bot_lt_succ _).ne'
  have h1 : ∀ i, i ≠ k → Function.update x.1.1 k c i = x.1.1 i := fun i hi => Function.update_of_ne hi _ _
  have h2 : Function.update x.1.1 k c k = c := Function.update_self _ _ _
  have h3 : ∀ i, Ok (Function.update x.1.1 k c i) := by
    intro i
    by_cases hi : i = k
    · subst hi
      rw [h2]
      exact ⟨hc.trans (x.1.2.1 i), hc1⟩
    · rw [h1 i hi]
      exact ⟨x.1.2.1 i, fun h => hi (limit_unique x.1 h hk)⟩
  refine ⟨mk _ h3 fun i hi => ?_, hM _ (fun i _ hik => h1 i hik) (by change _ < Function.update x.1.1 k c k; rw [h2]; exact Order.lt_succ _)
    (by change Function.update x.1.1 k c k ≤ _; rw [h2]; exact hc.le), h3⟩
  by_cases hi1 : i = k
  · subst hi1
    rw [h2] at hi
    exact absurd hi hc0
  rw [h1 i hi1] at hi
  have h4 := x.2 i hi
  rw [h1 (i + 1) (fun h5 => limit_ne_zero hk (h5 ▸ h4))]
  exact h4

theorem dense_isolated : Dense {x : ZeroSpace L | IsOpen ({x} : Set (ZeroSpace L))} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  obtain ⟨V, hV, rfl⟩ := isClosedEmbedding_val.isInducing.isOpen_iff.1 hU
  obtain ⟨y, hy, hyo⟩ := exists_ordinary hV x hx
  obtain ⟨n, hn⟩ := exists_pre_subset hV hy
  let z : ℕ → Ordinal.{0} := fun i => if i < n then ltr L y i else 0
  have hz : ∀ i, Ok (z i) := by
    intro i
    by_cases hi : i < n
    · simp only [z, ite_eq_left hi]
      exact hyo i
    · simp only [z, ite_eq_right hi]
      exact ok_zero
  have hz0 : ∀ i, z i = 0 → z (i + 1) = 0 := by
    intro i hi
    by_cases h1 : i + 1 < n
    · simp only [z, ite_eq_left h1]
      simp only [z, ite_eq_left (by omega : i < n)] at hi
      exact y.2 i hi
    · simp only [z, ite_eq_right h1]
  refine ⟨mk z hz hz0, hn _ (pre_eq_iff.2 fun i hi => ?_), isolated_of_zero _ hz (n := n) ?_⟩
  · change z i = _
    simp only [z, ite_eq_left hi]
    rfl
  · change z n = 0
    simp only [z, ite_eq_right (lt_irrefl n)]

theorem ok_nat (n : ℕ) : Ok (n : Ordinal.{0}) :=
  ⟨(Ordinal.natCast_lt_omega0 n).trans_le (Ordinal.omega0_le_omega 1), fun h => absurd (Ordinal.omega0_le_of_isSuccLimit h) (not_le.2 (Ordinal.natCast_lt_omega0 n))⟩

/-- the isolated points `n, 0, 0, …` -/
def isoPt (n : ℕ) : ZeroSpace L := mk (fun i => if i = 0 then (n : Ordinal.{0}) else 0)
  (fun i => by by_cases hi : i = 0 <;> simp only [hi, ite_true, ite_false]; exacts [ok_nat n, ok_zero]) fun i _ => by simp

theorem ltr_isoPt_zero (n : ℕ) : ltr L (isoPt n) 0 = n := by simp [ltr, isoPt, mk]

theorem ltr_isoPt_succ (n i : ℕ) : ltr L (isoPt n) (i + 1) = 0 := by simp [ltr, isoPt, mk]

theorem isoPt_injective : Function.Injective (isoPt (L := L)) := by
  intro m n h
  have := congrArg (fun x => ltr L x 0) h
  simp only [ltr_isoPt_zero] at this
  exact_mod_cast this

theorem isolated_isoPt (n : ℕ) : IsOpen ({isoPt n} : Set (ZeroSpace L)) := by
  refine isolated_of_zero _ (fun i => ?_) (n := 1) (ltr_isoPt_succ n 0)
  rcases i with _ | i
  · rw [ltr_isoPt_zero]
    exact ok_nat n
  · rw [ltr_isoPt_succ]
    exact ok_zero

theorem isClosed_range_isoPt : IsClosed (range (isoPt (L := L))) := by
  have h1 : range (isoPt (L := L)) = {x | ltr L x 0 ≤ ω} ∩ {x | ltr L x 1 = 0} := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨by rw [mem_ofPred_eq, ltr_isoPt_zero]; exact (Ordinal.natCast_lt_omega0 n).le, ltr_isoPt_succ n 0⟩
    · rintro ⟨h1, h2⟩
      have h3 : ltr L x 0 < ω := by
        refine lt_of_le_of_ne h1 fun h3 => ?_
        have h4 : IsSuccLimit (x.1.1 0) := by
          change IsSuccLimit (ltr L x 0)
          rw [h3]
          exact isSuccLimit_omega0
        have h5 := lim_code x.1 h4
        have h6 : code (x.1.1 0) 0 = 0 := h5.symm.trans h2
        exact absurd (lt_code (x.1.1 0) 0) (by rw [h6]; exact not_lt_zero)
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 h3
      refine ⟨n, ltr_injective (funext fun i => ?_)⟩
      rcases i with _ | i
      · rw [ltr_isoPt_zero, hn]
      · rw [ltr_isoPt_succ, ltr_zero x h2 (i + 1) (by omega)]
  rw [h1]
  exact (clopen_ltr_le 0 ω).1.inter (clopen_ltr_eq 1 ok_zero.2).1

/-- the point `1, 1, 1, …` -/
def onePt : ZeroSpace L := mk (fun _ => 1) (fun _ => by have := ok_nat 1; rwa [Nat.cast_one] at this) fun _ h => absurd h one_ne_zero

/-- the points `1, …, 1, 0, 0, …` with `n` letters `1` -/
def oneSeq (n : ℕ) : ZeroSpace L := mk (fun i => if i < n then 1 else 0)
  (fun i => by by_cases hi : i < n <;> simp only [hi, ite_true, ite_false]; exacts [by have := ok_nat 1; rwa [Nat.cast_one] at this, ok_zero])
  fun i hi => by
    by_cases h : i < n
    · simp [h] at hi
    · simp [show ¬ i + 1 < n by omega]

theorem oneSeq_ne (n : ℕ) : oneSeq n ≠ onePt (L := L) := by
  intro h
  have := congrArg (fun x => ltr L x n) h
  simp [ltr, oneSeq, onePt, mk] at this

theorem tendsto_oneSeq : Tendsto (oneSeq (L := L)) atTop (𝓝 onePt) := by
  refine isClosedEmbedding_val.isInducing.tendsto_nhds_iff.2 (tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => ?_))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with n hn
  change (1 : Ordinal.{0}) = if i < n then 1 else 0
  rw [ite_eq_left hn]

end Homogeneous

end SelectionPowers

end SubspacePart

/-! ## The theorem -/

section TheoremPart

open Set Topology TopologicalSpace Ordinal Order Filter

namespace SelectionPowers

open SelectionDimension

section Dimension

variable {L : List Ordinal.{0} → Set Ordinal.{0}}

theorem one_add_limit {a : Ordinal.{0}} (h : IsSuccLimit (1 + a)) : IsSuccLimit a ∧ 1 + a = a := by
  have h1 : ω ≤ a := by
    by_contra h2
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (not_le.1 h2)
    have h3 := ok_nat (1 + n)
    rw [Nat.cast_add, Nat.cast_one] at h3
    exact h3.2 h
  have h2 := Ordinal.one_add_of_omega0_le h1
  exact ⟨h2 ▸ h, h2⟩

theorem limit_one_add {a : Ordinal.{0}} (h : IsSuccLimit a) : 1 + a = a :=
  Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit h)

/-- the sets of limit letters after a shift of the finite letters -/
def shiftL (L : List Ordinal.{0} → Set Ordinal.{0}) : List Ordinal.{0} → Set Ordinal.{0} := fun u => L (u.map (1 + ·))

theorem pre_shift (x : ℕ → Ordinal.{0}) (n : ℕ) : pre (fun i => 1 + x i) n = (pre x n).map (1 + ·) := by
  simp [pre, List.map_map, Function.comp_def]

theorem one_add_lt {a : Ordinal.{0}} (ha : a < ω₁) : 1 + a < ω₁ := by
  have h1 := add_nat_lt_omega1 ha 1
  rw [Nat.cast_one] at h1
  refine lt_of_le_of_lt ?_ h1
  by_cases h : ω ≤ a
  · rw [Ordinal.one_add_of_omega0_le h]
    exact (lt_add_one a).le
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (not_le.1 h)
    exact_mod_cast (add_comm 1 n).le

theorem one_add_ne_zero (a : Ordinal.{0}) : 1 + a ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one (le_self_add (a := (1 : Ordinal.{0})) (b := a))).ne'

/-- the map that adds `1` in front of every letter -/
def shift (x : space (shiftL L)) : ZeroSpace L :=
  ⟨⟨fun i => 1 + x.1 i, fun i => one_add_lt (x.2.1 i), fun i hi => by
      obtain ⟨h1, h2⟩ := one_add_limit hi
      obtain ⟨h3, h4, h5⟩ := x.2.2 i h1
      refine ⟨?_, ?_, fun j hj => ?_⟩
      · rw [pre_shift]
        change 1 + x.1 i ∈ _
        rw [h2]
        exact h3
      · change 1 + x.1 (i + 1) = 1 + x.1 i + _
        rw [h4, add_assoc]
      · obtain ⟨h, hh, h6⟩ := h5 j hj
        refine ⟨h, hh, ?_⟩
        change 1 + x.1 j = _
        rw [h6, ← add_assoc, limit_one_add hh]⟩,
    fun i hi => absurd hi (one_add_ne_zero _)⟩

theorem isClosedEmbedding_one_add : IsClosedEmbedding (fun a : Ordinal.{0} => 1 + a) := by
  have h1 : range (fun a : Ordinal.{0} => 1 + a) = Ici 1 := by
    ext a
    exact ⟨by rintro ⟨b, rfl⟩; exact le_self_add (a := (1 : Ordinal.{0})) (b := b), fun h => ⟨a - 1, Ordinal.add_sub_cancel_of_le h⟩⟩
  have h2 : StrictMono (fun a : Ordinal.{0} => 1 + a) := fun a b h => (add_lt_add_iff_left 1).2 h
  exact ⟨h2.isEmbedding_of_ordConnected (h1 ▸ ordConnected_Ici), h1 ▸ isClosed_Ici⟩

theorem continuous_ltr : Continuous (ltr L) := continuous_subtype_val.comp continuous_subtype_val

theorem isClosedEmbedding_shift : IsClosedEmbedding (shift (L := L)) := by
  have h1 : IsEmbedding (Pi.map fun _ : ℕ => fun a : Ordinal.{0} => 1 + a) :=
    IsEmbedding.piMap fun _ => isClosedEmbedding_one_add.isEmbedding
  have h2 : IsEmbedding (ltr L ∘ shift) := h1.comp IsEmbedding.subtypeVal
  have h3 : Continuous (shift (L := L)) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact h1.continuous.comp continuous_subtype_val
  refine ⟨IsEmbedding.of_comp h3 continuous_ltr h2, ?_⟩
  have h4 : range (shift (L := L)) = ⋂ i, {y : ZeroSpace L | ltr L y i = 0}ᶜ := by
    ext y
    simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩ i
      exact one_add_ne_zero _
    · intro hy
      have h5 : ∀ i, 1 + (ltr L y i - 1) = ltr L y i := fun i =>
        Ordinal.add_sub_cancel_of_le (one_le_iff_pos.2 (pos_iff_ne_zero.2 (hy i)))
      have h6 : pre (ltr L y) = fun n => (pre (fun i => ltr L y i - 1) n).map (1 + ·) := by
        funext n
        rw [← pre_shift]
        simp only [h5]
      refine ⟨⟨fun i => ltr L y i - 1, fun i => (Ordinal.sub_le_self _ _).trans_lt (y.1.2.1 i), fun i hi => ?_⟩, ?_⟩
      · have h7 : ltr L y i - 1 = ltr L y i := (limit_one_add hi).symm.trans (h5 i)
        have h8 : IsSuccLimit (ltr L y i) := h7 ▸ hi
        obtain ⟨h9, h10, h11⟩ := y.1.2.2 i h8
        refine ⟨?_, ?_, fun j hj => ?_⟩
        · change ltr L y i - 1 ∈ L _
          rw [h7]
          have : pre (ltr L y) i = _ := congrFun h6 i
          rw [← this]
          exact h9
        · refine (add_right_inj 1).1 ?_
          refine (h5 (i + 1)).trans ?_
          rw [← add_assoc, h5 i]
          exact h10
        · obtain ⟨h, hh, h12⟩ := h11 j hj
          refine ⟨h, hh, (add_right_inj 1).1 ?_⟩
          refine (h5 j).trans ?_
          rw [← add_assoc, limit_one_add hh]
          exact h12
      · exact ltr_injective (funext fun i => h5 i)
  rw [h4]
  exact isClosed_iInter fun i => (clopen_ltr_eq i ok_zero.2).compl.1

/-- closed subspaces of strongly zero-dimensional spaces are strongly zero-dimensional -/
theorem stronglyZeroDimensional_of_isClosedEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {e : X → Y}
    (he : IsClosedEmbedding e) (hY : StronglyZeroDimensional Y) : StronglyZeroDimensional X := by
  intro A B hA hB hAB
  obtain ⟨C, hC, h1, h2⟩ := hY (e '' A) (e '' B) (he.isClosedMap A hA) (he.isClosedMap B hB)
    (disjoint_image_of_injective he.injective hAB)
  refine ⟨e ⁻¹' C, hC.preimage he.continuous, image_subset_iff.1 h1, ?_⟩
  rw [Set.disjoint_left] at h2 ⊢
  exact fun x hx hxB => h2 hx (mem_image_of_mem e hxB)

theorem not_stronglyZeroDimensional_zeroSpace (hL : ∀ u : List Ordinal.{0}, (∀ a ∈ u, a < ω₁) → Stat (L u)) :
    ¬ StronglyZeroDimensional (ZeroSpace L) := by
  intro h
  have h1 := stronglyZeroDimensional_of_isClosedEmbedding (isClosedEmbedding_shift (L := L)) h
  obtain ⟨A, B, hA, hB, hAB, h2⟩ := not_separated (L := shiftL L) fun u hu => hL _ fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact one_add_lt (hu b hb)
  exact h2 (h1 A B hA hB hAB)

end Dimension

section Final

variable {L : List Ordinal.{0} → Set Ordinal.{0}}

/-- the embedding `y ↦ (y, q, q, …)` of a space into its power -/
def fstEmb {Y : Type*} (q : Y) (y : Y) : ℕ → Y := fun m => if m = 0 then y else q

/-- the embeddings `y ↦ (y, q', q, q, …)` -/
def sndEmb {Y : Type*} (q q' : Y) (y : Y) : ℕ → Y := fun m => if m = 0 then y else if m = 1 then q' else q

theorem continuous_fstEmb {Y : Type*} [TopologicalSpace Y] (q : Y) : Continuous (fstEmb q) := by
  refine continuous_pi fun m => ?_
  by_cases hm : m = 0
  · simp only [fstEmb, hm, ite_true]
    exact continuous_id
  · simp only [fstEmb, hm, ite_false]
    exact continuous_const

theorem isEmbedding_fstEmb {Y : Type*} [TopologicalSpace Y] (q : Y) : IsEmbedding (fstEmb q) :=
  Function.LeftInverse.isEmbedding (g := fstEmb q) (f := fun z => z 0) (fun y => by simp [fstEmb]) (continuous_apply 0) (continuous_fstEmb q)

theorem isClosed_range_fstEmb {Y : Type*} [TopologicalSpace Y] [T1Space Y] (q : Y) : IsClosed (range (fstEmb q)) := by
  have h1 : range (fstEmb q) = ⋂ m ∈ {m : ℕ | m ≠ 0}, (fun z : ℕ → Y => z m) ⁻¹' {q} := by
    ext z
    simp only [mem_range, mem_iInter, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl⟩ m hm
      simp [fstEmb, hm]
    · intro h
      refine ⟨z 0, funext fun m => ?_⟩
      by_cases hm : m = 0
      · simp [fstEmb, hm]
      · simp [fstEmb, hm, h m hm]
  rw [h1]
  exact isClosed_biInter fun m _ => isClosed_singleton.preimage (continuous_apply m)

theorem isClosed_range_sndEmb {Y : Type*} [TopologicalSpace Y] [T1Space Y] (q q' : Y) : IsClosed (range (sndEmb q q')) := by
  have h1 : range (sndEmb q q') = ⋂ m ∈ {m : ℕ | m ≠ 0}, (fun z : ℕ → Y => z m) ⁻¹' {if m = 1 then q' else q} := by
    ext z
    simp only [mem_range, mem_iInter, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl⟩ m hm
      simp [sndEmb, hm]
    · intro h
      refine ⟨z 0, funext fun m => ?_⟩
      by_cases hm : m = 0
      · simp [sndEmb, hm]
      · simp only [sndEmb, hm, ite_false]
        exact (h m hm).symm
  rw [h1]
  exact isClosed_biInter fun m _ => isClosed_singleton.preimage (continuous_apply m)

/-- If the countable power of a space with a nontrivial convergent sequence can be embedded in an ordered space, then the
space is strongly zero-dimensional. -/
theorem stronglyZeroDimensional_of_order_pow {Y Z : Type*} [TopologicalSpace Y] [T1Space Y] {q : Y} {s : ℕ → Y}
    (hs : Tendsto s atTop (𝓝 q)) (hsq : ∀ n, s n ≠ q) [LinearOrder Z] [TopologicalSpace Z] [OrderTopology Z] {h : (ℕ → Y) → Z}
    (hh : IsEmbedding h) : StronglyZeroDimensional Y := by
  refine stronglyZeroDimensional_of_order (fun y => h (fstEmb q y)) (hh.comp (isEmbedding_fstEmb q))
    (fun n y => h (sndEmb q (s n) y)) (fun n y hy => ?_) fun y => (hh.continuous.tendsto _).comp ?_
  · have h1 : fstEmb q y ∈ closure (range (sndEmb q (s n))) := by
      rw [hh.closure_eq_preimage_closure_image, ← range_comp]
      exact hy
    rw [(isClosed_range_sndEmb q (s n)).closure_eq] at h1
    obtain ⟨y', hy'⟩ := h1
    have := congrFun hy' 1
    exact hsq n (by simpa [sndEmb, fstEmb] using this)
  · refine tendsto_pi_nhds.2 fun m => ?_
    by_cases hm : m = 0
    · simp only [sndEmb, fstEmb, hm, ite_true]
      exact tendsto_const_nhds
    by_cases hm1 : m = 1
    · subst hm1
      simpa [sndEmb, fstEmb] using hs
    · simp only [sndEmb, fstEmb, hm, hm1, ite_false]
      exact tendsto_const_nhds

/-- All nonempty closed subspaces of the countable power of the space have continuous selections. -/
theorem hasSelection_of_closed_power (hdisj : ∀ u v g, g ∈ L u → g ∈ L v → u = v)
    (hlim : ∀ u g, g ∈ L u → IsSuccLimit g ∧ g < ω₁) {Z : Type*} [TopologicalSpace Z] [Nonempty Z] {e : Z → ℕ → space L}
    (he : IsClosedEmbedding e) : HasSelection (closedFamily Z) := by
  have := zeroDimensional_space L
  have hz : ZeroDimensionalSpace (ℕ → space L) := by
    refine ZeroDimensionalSpace.of_isTopologicalBasis (u := {s | IsClopen s}) (fun s hs => hs) ?_
    refine isTopologicalBasis_of_isOpen_of_nhds (fun s hs => hs.2) fun x U hx hU => ?_
    exact exists_isClopen_pow x U hU hx
  have : ZeroDimensionalSpace Z := zeroDimensional_of_isInducing he.isInducing
  have : T1Space Z := he.isEmbedding.t1Space
  exact ((HasScheme.pi fun _ => hasScheme_space hdisj hlim).of_isClosedEmbedding he).hasSelection

/-- **Theorem.** There is a completely metrizable space `X` with a base of clopen sets that is not strongly zero-dimensional, such
that every nonempty closed subspace of the countable power of `X` has a continuous selection for its nonempty closed subsets.
(`X` is the space of the answer to Question 15.) -/
theorem powers_of_space : ∃ (X : Type 1) (_ : TopologicalSpace X), IsCompletelyMetrizableSpace X ∧ ZeroDimensionalSpace X ∧
    ¬ StronglyZeroDimensional X ∧ ∀ Z : Set (ℕ → X), IsClosed Z → Z.Nonempty → HasSelection (closedFamily Z) := by
  obtain ⟨L₀, h1, h2⟩ := exists_disjoint_stat
  let L : List Ordinal.{0} → Set Ordinal.{0} := fun u => {g | g ∈ L₀ u ∧ IsSuccLimit g ∧ g < ω₁}
  have hdisj : ∀ u v g, g ∈ L u → g ∈ L v → u = v := fun u v g hu hv => h1 u v g hu.1 hv.1
  have hlim : ∀ u g, g ∈ L u → IsSuccLimit g ∧ g < ω₁ := fun u g h => h.2
  have hstat : ∀ u : List Ordinal.{0}, (∀ a ∈ u, a < ω₁) → Stat (L u) := fun u hu =>
    (h2 u hu).mono fun g h3 h4 h5 => ⟨h3, h4, h5⟩
  refine ⟨space L, inferInstance, isCompletelyMetrizableSpace_space L, zeroDimensional_space L, ?_, ?_⟩
  · intro h
    obtain ⟨A, B, hA, hB, hAB, h3⟩ := not_separated hstat
    exact h3 (h A B hA hB hAB)
  · intro Z hZ hZne
    have : Nonempty Z := hZne.to_subtype
    exact hasSelection_of_closed_power hdisj hlim (e := (Subtype.val : Z → ℕ → space L)) hZ.isClosedEmbedding_subtypeVal

/-- **Theorem.** There is a homogeneous completely metrizable space with a base of clopen sets whose nonempty closed
subsets have a continuous selection, but which is not strongly zero-dimensional and not homeomorphic to a subspace of an ordered space.
So it is not orderable. -/
theorem homogeneous_example : ∃ (X : Type) (_ : TopologicalSpace X), Infinite X ∧ IsCompletelyMetrizableSpace X ∧
    ZeroDimensionalSpace X ∧ (∀ a b : X, ∃ h : X ≃ₜ X, h a = b) ∧ HasSelection (closedFamily X) ∧
    ¬ StronglyZeroDimensional X ∧
    ∀ (Z : Type u) [LinearOrder Z] [TopologicalSpace Z] [OrderTopology Z] (e : X → Z), ¬ IsEmbedding e := by
  obtain ⟨L₀, h1, h2⟩ := exists_disjoint_stat
  let L : List Ordinal.{0} → Set Ordinal.{0} := fun u => {g | g ∈ L₀ u ∧ IsSuccLimit g ∧ g < ω₁}
  have hdisj : ∀ u v g, g ∈ L u → g ∈ L v → u = v := fun u v g hu hv => h1 u v g hu.1 hv.1
  have hlim : ∀ u g, g ∈ L u → IsSuccLimit g ∧ g < ω₁ := fun u g h => h.2
  have hstat : ∀ u : List Ordinal.{0}, (∀ a ∈ u, a < ω₁) → Stat (L u) := fun u hu =>
    (h2 u hu).mono fun g h3 h4 h5 => ⟨h3, h4, h5⟩
  let P := ℕ → ZeroSpace L
  have hne : Nonempty P := ⟨fun _ => onePt⟩
  have hz : ZeroDimensionalSpace P := by
    refine ZeroDimensionalSpace.of_isTopologicalBasis (u := {s | IsClopen s}) (fun s hs => hs) ?_
    refine isTopologicalBasis_of_isOpen_of_nhds (fun s hs => hs.2) fun x U hx hU => ?_
    exact exists_isClopen_pow x U hU hx
  have hc : IsCompletelyMetrizableSpace P := inferInstance
  have hsel : HasSelection (closedFamily P) :=
    (HasScheme.pi fun _ => (hasScheme_space hdisj hlim).of_isClosedEmbedding isClosedEmbedding_val).hasSelection
  have hd : ¬ StronglyZeroDimensional P := fun h => not_stronglyZeroDimensional_zeroSpace hstat
    (stronglyZeroDimensional_of_isClosedEmbedding ⟨isEmbedding_fstEmb onePt, isClosed_range_fstEmb onePt⟩ h)
  have hh : ∀ a b : P, ∃ h : P ≃ₜ P, h a = b := fun a b =>
    homogeneous_pow dense_isolated isoPt isoPt_injective isolated_isoPt isClosed_range_isoPt a b
  have hi : Infinite P := by
    refine Infinite.of_injective (fun n : ℕ => fstEmb onePt (isoPt n)) fun m n h => isoPt_injective (L := L) ?_
    simpa [fstEmb] using congrFun h 0
  -- the same space with a small type
  have hsmall : Small.{0} P := by
    have : Small.{0} (Iio (ω₁ : Ordinal.{0})) := inferInstance
    exact small_of_injective (β := ℕ → ℕ → Iio (ω₁ : Ordinal.{0})) (f := fun x j i => ⟨ltr L (x j) i, (x j).1.2.1 i⟩) fun x y h =>
      funext fun j => ltr_injective (funext fun i => congrArg Subtype.val (congrFun (congrFun h j) i))
  let e : P ≃ Shrink.{0} P := equivShrink _
  let : TopologicalSpace (Shrink.{0} P) := TopologicalSpace.induced e.symm inferInstance
  let h : Shrink.{0} P ≃ₜ P := e.symm.toHomeomorphOfIsInducing ⟨rfl⟩
  refine ⟨Shrink.{0} P, inferInstance, Infinite.of_injective e e.injective, h.isClosedEmbedding.IsCompletelyMetrizableSpace,
    zeroDimensional_of_isInducing h.isInducing, fun a b => ?_, hasSelection_homeomorph h.symm hsel,
    fun h3 => hd (stronglyZeroDimensional_homeomorph h h3), fun Z _ _ _ g hg => ?_⟩
  · obtain ⟨g, hg⟩ := hh (h a) (h b)
    exact ⟨(h.trans g).trans h.symm, by simp [hg]⟩
  · exact not_stronglyZeroDimensional_zeroSpace hstat
      (stronglyZeroDimensional_of_order_pow tendsto_oneSeq oneSeq_ne (hg.comp h.symm.isEmbedding))

/-- **Question 14** of Gutev and Nogura: a homogeneous metrizable space with a continuous selection for its nonempty closed
subsets that is not orderable. -/
theorem question_14 : ∃ (X : Type) (_ : TopologicalSpace X), Infinite X ∧ MetrizableSpace X ∧
    (∀ a b : X, ∃ h : X ≃ₜ X, h a = b) ∧ HasSelection (closedFamily X) ∧ ¬ ∃ _ : LinearOrder X, OrderTopology X := by
  obtain ⟨X, t, h1, h2, -, h4, h5, -, h7⟩ := homogeneous_example.{0}
  exact ⟨X, t, h1, inferInstance, h4, h5, fun ⟨l, hl⟩ => h7 X id IsEmbedding.id⟩

end Final

end SelectionPowers

end TheoremPart

#print axioms SelectionPowers.question_14
#print axioms SelectionPowers.homogeneous_example
#print axioms SelectionPowers.powers_of_space
#print axioms SelectionPowers.hasSelection_of_closed_power
