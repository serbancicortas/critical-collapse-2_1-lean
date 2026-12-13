module

public import Mathlib
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV
public import CriticalCollapse.Proofs.Loc4.ClassUJ

/-!
# LOC4-PROD, part (P1): Leibniz bounds for the top-order seminorms

`|f|_j = max_{|β|=j} sup |∂^β f|` is expressed through bounds on all
`∂_ρ^a ∂_t^b f` with `a + b = j` (frozen within-set partials `partialU`, `partialV`). Proof:
iterated one-direction Leibniz rule, the mixed two-variable rule, and Vandermonde regrouping
. Parts (P2)–(P4) of the node are not proved here.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4

open Set Finset

/-- Within-set directional derivative `∂_e f = fderivWithin ℝ f D · e`
(`e = (1,0)` gives the frozen `partialU`, `e = (0,1)` gives `partialV`). -/
noncomputable def dirD (D : Set (ℝ × ℝ)) (e : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ f D p e

variable {D : Set (ℝ × ℝ)} {e : ℝ × ℝ}

theorem contDiffOn_dirD {n : ℕ} (hs : UniqueDiffOn ℝ D) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f D) : ContDiffOn ℝ n (dirD D e f) D := by
  have h := hf.fderivWithin hs (m := n) (by push_cast; exact le_rfl)
  exact h.clm_apply contDiffOn_const

theorem iterate_dirD_congr (n : ℕ) :
    ∀ {u v : ℝ × ℝ → ℝ}, EqOn u v D → EqOn ((dirD D e)^[n] u) ((dirD D e)^[n] v) D := by
  induction n with
  | zero => intro u v h; simpa using h
  | succ n ih =>
    intro u v h
    simp only [Function.iterate_succ_apply]
    apply ih
    intro p hp
    simp only [dirD, fderivWithin_congr' h hp]

theorem iterate_dirD_add (hs : UniqueDiffOn ℝ D) (n : ℕ) :
    ∀ {u v : ℝ × ℝ → ℝ}, ContDiffOn ℝ n u D → ContDiffOn ℝ n v D →
      EqOn ((dirD D e)^[n] (fun q => u q + v q))
        (fun q => (dirD D e)^[n] u q + (dirD D e)^[n] v q) D := by
  induction n with
  | zero => intro u v _ _; simp [EqOn]
  | succ n ih =>
    intro u v hu hv
    simp only [Function.iterate_succ_apply]
    have hstep : EqOn (dirD D e (fun q => u q + v q))
        (fun q => dirD D e u q + dirD D e v q) D := by
      intro p hp
      have du := (hu.differentiableOn (by simp)) p hp
      have dv := (hv.differentiableOn (by simp)) p hp
      simp [dirD, fderivWithin_fun_add (hs p hp) du dv]
    intro p hp
    rw [iterate_dirD_congr n hstep hp]
    exact ih (contDiffOn_dirD hs hu) (contDiffOn_dirD hs hv) hp

/-- Leibniz rule along one direction:
`∂_e^n (f g) = Σ_{i+j=n} binom(n,i) ∂_e^i f ∂_e^j g` on `D`. -/
theorem iterate_dirD_mul (hs : UniqueDiffOn ℝ D) (n : ℕ) :
    ∀ {f g : ℝ × ℝ → ℝ}, ContDiffOn ℝ n f D → ContDiffOn ℝ n g D →
      EqOn ((dirD D e)^[n] (fun q => f q * g q))
        (fun q => ∑ ij ∈ antidiagonal n,
          (n.choose ij.1 : ℝ) * ((dirD D e)^[ij.1] f q * (dirD D e)^[ij.2] g q)) D := by
  induction n with
  | zero => intro f g _ _ p _; simp
  | succ n ih =>
    intro f g hf hg
    simp only [Function.iterate_succ_apply]
    have hf1 : ContDiffOn ℝ n (dirD D e f) D := contDiffOn_dirD hs hf
    have hg1 : ContDiffOn ℝ n (dirD D e g) D := contDiffOn_dirD hs hg
    have hfn : ContDiffOn ℝ n f D := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hgn : ContDiffOn ℝ n g D := hg.of_le (by exact_mod_cast Nat.le_succ n)
    have hstep : EqOn (dirD D e (fun q => f q * g q))
        (fun q => f q * dirD D e g q + dirD D e f q * g q) D := by
      intro p hp
      have df := (hf.differentiableOn (by simp)) p hp
      have dg := (hg.differentiableOn (by simp)) p hp
      simp [dirD, fderivWithin_fun_mul (hs p hp) df dg]; ring
    intro p hp
    have key := Finset.sum_antidiagonal_choose_succ_mul (R := ℝ)
      (fun i j => (dirD D e)^[i] f p * (dirD D e)^[j] g p) n
    rw [iterate_dirD_congr n hstep hp, iterate_dirD_add hs n (hfn.mul hg1) (hf1.mul hgn) hp]
    dsimp only
    rw [ih hfn hg1 hp, ih hf1 hgn hp, key]
    congr 1
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hij' : ij.1 + ij.2 = n := by simpa using hij
    rw [Nat.choose_symm_of_eq_add hij'.symm, ← Function.iterate_succ_apply (dirD D e) ij.1 f,
      Function.iterate_succ_apply' (dirD D e) ij.1 f]

theorem contDiffOn_iterate_dirD (hs : UniqueDiffOn ℝ D) (j : ℕ) :
    ∀ (n : ℕ) {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ (n + j : ℕ) f D →
      ContDiffOn ℝ n ((dirD D e)^[j] f) D := by
  induction j with
  | zero => intro n f hf; simpa using hf
  | succ j ih =>
    intro n f hf
    rw [Function.iterate_succ_apply]
    exact ih n (contDiffOn_dirD hs (by rw [show n + j + 1 = n + (j + 1) by omega]; exact hf))

theorem iterate_dirD_sum {ι : Type*} (hs : UniqueDiffOn ℝ D) (S : Finset ι) (w : ι → ℝ)
    (n : ℕ) : ∀ {u : ι → ℝ × ℝ → ℝ}, (∀ k ∈ S, ContDiffOn ℝ n (u k) D) →
      EqOn ((dirD D e)^[n] (fun q => ∑ k ∈ S, w k * u k q))
        (fun q => ∑ k ∈ S, w k * (dirD D e)^[n] (u k) q) D := by
  induction n with
  | zero => intro u _ p _; simp
  | succ n ih =>
    intro u hu
    simp only [Function.iterate_succ_apply]
    have hstep : EqOn (dirD D e (fun q => ∑ k ∈ S, w k * u k q))
        (fun q => ∑ k ∈ S, w k * dirD D e (u k) q) D := by
      intro p hp
      have h : HasFDerivWithinAt (fun q => ∑ k ∈ S, w k * u k q)
          (∑ k ∈ S, w k • fderivWithin ℝ (u k) D p) D p :=
        HasFDerivWithinAt.fun_sum fun k hk =>
          ((((hu k hk).differentiableOn (by simp)) p hp).hasFDerivWithinAt).const_mul (w k)
      simp [dirD, h.fderivWithin (hs p hp)]
    intro p hp
    rw [iterate_dirD_congr n hstep hp]
    exact ih (fun k hk => contDiffOn_dirD hs (hu k hk)) hp

/-- Mixed iterated derivative `∂_{e₁}^a ∂_{e₂}^b f`. -/
noncomputable def mixD (D : Set (ℝ × ℝ)) (e₁ e₂ : ℝ × ℝ) (a b : ℕ) (f : ℝ × ℝ → ℝ) :
    ℝ × ℝ → ℝ :=
  (dirD D e₁)^[a] ((dirD D e₂)^[b] f)

/-- Two-variable Leibniz rule for `∂_{e₁}^a ∂_{e₂}^b (f g)` on `D`. -/
theorem mixD_mul (hs : UniqueDiffOn ℝ D) (e₁ e₂ : ℝ × ℝ) (a b : ℕ) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (a + b : ℕ) f D) (hg : ContDiffOn ℝ (a + b : ℕ) g D) :
    EqOn (mixD D e₁ e₂ a b (fun q => f q * g q))
      (fun q => ∑ cd ∈ antidiagonal b, (b.choose cd.1 : ℝ) *
        ∑ cd' ∈ antidiagonal a, (a.choose cd'.1 : ℝ) *
          (mixD D e₁ e₂ cd'.1 cd.1 f q * mixD D e₁ e₂ cd'.2 cd.2 g q)) D := by
  have hfb : ContDiffOn ℝ (b : ℕ) f D := hf.of_le (by exact_mod_cast Nat.le_add_left b a)
  have hgb : ContDiffOn ℝ (b : ℕ) g D := hg.of_le (by exact_mod_cast Nat.le_add_left b a)
  have h1 := iterate_dirD_mul (e := e₂) hs b hfb hgb
  have hreg : ∀ cd ∈ antidiagonal b, ContDiffOn ℝ a
      (fun q => (dirD D e₂)^[cd.1] f q * (dirD D e₂)^[cd.2] g q) D := by
    intro cd hcd
    have hcd' : cd.1 + cd.2 = b := by simpa using hcd
    have F1 : ContDiffOn ℝ (a : ℕ) ((dirD D e₂)^[cd.1] f) D :=
      (contDiffOn_iterate_dirD hs cd.1 a (hf.of_le (by exact_mod_cast (by omega)))).of_le le_rfl
    have G1 : ContDiffOn ℝ (a : ℕ) ((dirD D e₂)^[cd.2] g) D :=
      (contDiffOn_iterate_dirD hs cd.2 a (hg.of_le (by exact_mod_cast (by omega)))).of_le le_rfl
    exact F1.mul G1
  intro p hp
  simp only [mixD]
  rw [iterate_dirD_congr a h1 hp, iterate_dirD_sum hs _ _ a hreg hp]
  refine Finset.sum_congr rfl fun cd hcd => ?_
  have hcd' : cd.1 + cd.2 = b := by simpa using hcd
  congr 1
  have F1 : ContDiffOn ℝ (a : ℕ) ((dirD D e₂)^[cd.1] f) D :=
    contDiffOn_iterate_dirD hs cd.1 a (hf.of_le (by exact_mod_cast (by omega)))
  have G1 : ContDiffOn ℝ (a : ℕ) ((dirD D e₂)^[cd.2] g) D :=
    contDiffOn_iterate_dirD hs cd.2 a (hg.of_le (by exact_mod_cast (by omega)))
  exact iterate_dirD_mul hs a F1 G1 hp

/-- Vandermonde regrouping: `Σ_{c+d=b} Σ_{c'+d'=a} C(b,c) C(a,c') h(c'+c) = Σ_{i≤a+b} C(a+b,i) h(i)`. -/
theorem vandermonde_regroup (a b : ℕ) (h : ℕ → ℝ) :
    ∑ cd ∈ antidiagonal b, (b.choose cd.1 : ℝ) *
        ∑ cd' ∈ antidiagonal a, (a.choose cd'.1 : ℝ) * h (cd'.1 + cd.1) =
      ∑ i ∈ range (a + b + 1), ((a + b).choose i : ℝ) * h i := by
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (s := range (a + 1) ×ˢ range (b + 1))
    (t := range (a + b + 1)) (g := fun x => x.1 + x.2)
    (fun x hx => by
      simp only [Finset.mem_product, Finset.mem_range] at hx ⊢; omega)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.add_choose_eq, Nat.cast_sum, Finset.sum_mul]
  have hsub : (range (a + 1) ×ˢ range (b + 1)).filter (fun x => x.1 + x.2 = i) ⊆
      antidiagonal i := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    simpa using hx.2
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter] at hx
    rw [hx.2]; push_cast; ring
  · intro x hx hnot
    have hx' : x.1 + x.2 = i := by simpa using hx
    have : a < x.1 ∨ b < x.2 := by
      by_contra hc
      push Not at hc
      exact hnot (by simp [Finset.mem_filter, Finset.mem_product]; omega)
    rcases this with h1 | h1
    · simp [Nat.choose_eq_zero_of_lt h1]
    · simp [Nat.choose_eq_zero_of_lt h1]

/-- Leibniz bound for the mixed derivatives `∂_{e₁}^a ∂_{e₂}^b`. -/
theorem mixD_mul_bound (hs : UniqueDiffOn ℝ D) (e₁ e₂ : ℝ × ℝ) (j : ℕ) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ j f D) (hg : ContDiffOn ℝ j g D) (A B : ℕ → ℝ)
    (hA : ∀ a b : ℕ, a + b ≤ j → ∀ p ∈ D, |mixD D e₁ e₂ a b f p| ≤ A (a + b))
    (hB : ∀ a b : ℕ, a + b ≤ j → ∀ p ∈ D, |mixD D e₁ e₂ a b g p| ≤ B (a + b)) :
    ∀ a b : ℕ, a + b = j → ∀ p ∈ D,
      |mixD D e₁ e₂ a b (fun q => f q * g q) p| ≤
        ∑ i ∈ range (j + 1), (j.choose i : ℝ) * A i * B (j - i) := by
  intro a b hab p hp
  subst hab
  rw [mixD_mul hs e₁ e₂ a b hf hg hp]
  calc _ ≤ ∑ cd ∈ antidiagonal b, (b.choose cd.1 : ℝ) *
        ∑ cd' ∈ antidiagonal a, (a.choose cd'.1 : ℝ) *
          (A (cd'.1 + cd.1) * B (cd'.2 + cd.2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun cd hcd => ?_)
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun cd' hcd' => ?_)
        have h1 : cd.1 + cd.2 = b := by simpa using hcd
        have h2 : cd'.1 + cd'.2 = a := by simpa using hcd'
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hX := hA cd'.1 cd.1 (by omega) p hp
        have hY := hB cd'.2 cd.2 (by omega) p hp
        exact mul_le_mul hX hY (abs_nonneg _) ((abs_nonneg _).trans hX)
    _ = ∑ cd ∈ antidiagonal b, (b.choose cd.1 : ℝ) *
        ∑ cd' ∈ antidiagonal a, (a.choose cd'.1 : ℝ) *
          (fun i => A i * B (a + b - i)) (cd'.1 + cd.1) := by
        refine Finset.sum_congr rfl fun cd hcd => ?_
        congr 1
        refine Finset.sum_congr rfl fun cd' hcd' => ?_
        have h1 : cd.1 + cd.2 = b := by simpa using hcd
        have h2 : cd'.1 + cd'.2 = a := by simpa using hcd'
        simp only
        congr 3
        omega
    _ = _ := by
        rw [vandermonde_regroup a b (fun i => A i * B (a + b - i))]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- Graph node LOC4-PROD, part (P1), two factors: Leibniz bound for the
top-order seminorms `|f|_j = max_{|β|=j} sup_D |∂^β f|`, with `∂^β = ∂_ρ^a ∂_t^b` the frozen
within-set partials `partialU`, `partialV` on `D` (`D = Δ_J` in the source; any set with unique
derivatives here). Stated for arbitrary bounds: if `|∂_ρ^a ∂_t^b f| ≤ A_{a+b}` and
`|∂_ρ^a ∂_t^b g| ≤ B_{a+b}` on `D` for `a + b ≤ j`, then every derivative of order `j` of `f g`
satisfies `|∂_ρ^a ∂_t^b (f g)| ≤ Σ_{i=0}^{j} binom(j,i) A_i B_{j−i}` on `D`. -/
theorem loc4Prod_leibniz (hs : UniqueDiffOn ℝ D) (j : ℕ) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ j f D) (hg : ContDiffOn ℝ j g D) (A B : ℕ → ℝ)
    (hA : ∀ a b : ℕ, a + b ≤ j → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] f) p| ≤ A (a + b))
    (hB : ∀ a b : ℕ, a + b ≤ j → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] g) p| ≤ B (a + b)) :
    ∀ a b : ℕ, a + b = j → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (fun q => f q * g q)) p| ≤
        ∑ i ∈ range (j + 1), (j.choose i : ℝ) * A i * B (j - i) :=
  mixD_mul_bound hs (1, 0) (0, 1) j hf hg A B hA hB

/-- `Δ_J` is convex. -/
theorem convex_deltaJ (t₀ δ : ℝ) : Convex ℝ (deltaJ t₀ δ) := by
  intro x hx y hy a b ha hb hab
  simp only [deltaJ, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  obtain rfl : b = 1 - a := by linarith
  refine ⟨by positivity, by nlinarith, ?_, ?_⟩
  · nlinarith [mul_nonneg ha (sub_nonneg.2 x3), mul_nonneg hb (sub_nonneg.2 y3)]
  · nlinarith [mul_nonneg ha (sub_nonneg.2 x4), mul_nonneg hb (sub_nonneg.2 y4)]

/-- `Δ_J` has unique derivatives when `δ > 0`. -/
theorem uniqueDiffOn_deltaJ (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : UniqueDiffOn ℝ (deltaJ t₀ δ) := by
  refine uniqueDiffOn_convex (convex_deltaJ t₀ δ) ⟨(δ / 8, t₀ + δ / 2), ?_⟩
  let U : Set (ℝ × ℝ) := {p | 0 < p.1} ∩ {p | p.1 < δ / 2} ∩ {p | t₀ + p.1 < p.2} ∩
    {p | p.2 < t₀ + δ - p.1}
  have hU : IsOpen U := by
    refine (((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      (isOpen_lt (continuous_const.add continuous_fst) continuous_snd)).inter
      (isOpen_lt continuous_snd (continuous_const.sub continuous_fst))
  have hsub : U ⊆ deltaJ t₀ δ := by
    intro p hp
    simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
    exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  have hq : ((δ / 8, t₀ + δ / 2) : ℝ × ℝ) ∈ U := by
    simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨⟨⟨by positivity, by linarith⟩, by linarith⟩, by linarith⟩
  exact interior_mono hsub (by rw [hU.interior_eq]; exact hq)

/-- Graph node LOC4-PROD, part (P1), two factors, on `Δ_J`
(`0 < δ`): if `|∂_ρ^a ∂_t^b f| ≤ A_{a+b}` and `|∂_ρ^a ∂_t^b g| ≤ B_{a+b}` on `Δ_J` for
`a + b ≤ j` (i.e. `|f|_i ≤ A_i`, `|g|_i ≤ B_i` for `i ≤ j`), then
`|∂_ρ^a ∂_t^b (f g)| ≤ Σ_{i=0}^{j} binom(j,i) A_i B_{j−i}` on `Δ_J` for `a + b = j`, i.e.
`|fg|_j ≤ Σ binom(j,i) |f|_i |g|_{j−i}`. -/
theorem loc4Prod_leibniz_deltaJ (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ j f (deltaJ t₀ δ)) (hg : ContDiffOn ℝ j g (deltaJ t₀ δ)) (A B : ℕ → ℝ)
    (hA : ∀ a b : ℕ, a + b ≤ j → ∀ p ∈ deltaJ t₀ δ,
      |(partialU (deltaJ t₀ δ))^[a] ((partialV (deltaJ t₀ δ))^[b] f) p| ≤ A (a + b))
    (hB : ∀ a b : ℕ, a + b ≤ j → ∀ p ∈ deltaJ t₀ δ,
      |(partialU (deltaJ t₀ δ))^[a] ((partialV (deltaJ t₀ δ))^[b] g) p| ≤ B (a + b)) :
    ∀ a b : ℕ, a + b = j → ∀ p ∈ deltaJ t₀ δ,
      |(partialU (deltaJ t₀ δ))^[a] ((partialV (deltaJ t₀ δ))^[b] (fun q => f q * g q)) p| ≤
        ∑ i ∈ range (j + 1), (j.choose i : ℝ) * A i * B (j - i) :=
  loc4Prod_leibniz (uniqueDiffOn_deltaJ t₀ hδ) j hf hg A B hA hB

/-- Graph node LOC4-PROD, part (P1), three factors: under bounds
`|∂_ρ^a ∂_t^b f| ≤ A_{a+b}`, `|∂_ρ^a ∂_t^b g| ≤ B_{a+b}`, `|∂_ρ^a ∂_t^b h| ≤ C_{a+b}` on `D` for
`a + b ≤ j`, every order-`j` derivative of `f g h` is bounded by the multinomial sum
`Σ_i Σ_k binom(j,i) binom(j−i,k) A_i B_k C_{j−i−k}` (coefficients summing to `3^j`,
`loc4Prod_multinomial_sum`). -/
theorem loc4Prod_leibniz_three (hs : UniqueDiffOn ℝ D) (j : ℕ) {f g h : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ j f D) (hg : ContDiffOn ℝ j g D) (hh : ContDiffOn ℝ j h D)
    (A B C : ℕ → ℝ)
    (hA : ∀ a b : ℕ, a + b ≤ j → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] f) p| ≤ A (a + b))
    (hB : ∀ a b : ℕ, a + b ≤ j → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] g) p| ≤ B (a + b))
    (hC : ∀ a b : ℕ, a + b ≤ j → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] h) p| ≤ C (a + b)) :
    ∀ a b : ℕ, a + b = j → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (fun q => f q * g q * h q)) p| ≤
        ∑ i ∈ range (j + 1), (j.choose i : ℝ) * A i *
          ∑ k ∈ range (j - i + 1), ((j - i).choose k : ℝ) * B k * C (j - i - k) := by
  have hfun : (fun q => f q * g q * h q) = fun q => f q * (fun q => g q * h q) q := by
    funext q; simp [mul_assoc]
  rw [hfun]
  refine loc4Prod_leibniz hs j hf (hg.mul hh) A
    (fun i => ∑ k ∈ range (i + 1), (i.choose k : ℝ) * B k * C (i - k)) hA ?_
  intro a b hab p hp
  exact loc4Prod_leibniz hs (a + b) (hg.of_le (by exact_mod_cast hab))
    (hh.of_le (by exact_mod_cast hab)) B C
    (fun a' b' h' p hp => hB a' b' (by omega) p hp)
    (fun a' b' h' p hp => hC a' b' (by omega) p hp) a b rfl p hp

/-- The multinomial coefficients of the three-factor Leibniz rule sum to `3^j`
. -/
theorem loc4Prod_multinomial_sum (j : ℕ) :
    ∑ i ∈ range (j + 1), j.choose i * ∑ k ∈ range (j - i + 1), (j - i).choose k = 3 ^ j := by
  simp only [Nat.sum_range_choose]
  have := (add_pow (1 : ℕ) 2 j).symm
  simp only [one_pow, one_mul] at this
  rw [show (1 + 2 : ℕ) = 3 by rfl] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

end Loc4
end CriticalCollapse
