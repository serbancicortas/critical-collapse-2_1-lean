module

public import CriticalCollapse.Proofs.BondiGauge160.IntegralChart

@[expose] public section

namespace CriticalCollapse.BondiGauge160

open Set Filter Topology

/-- Continuity/smoothness of the integrand `s ↦ 2 ∂_v r(s,s)` of `u_B` on a set of diagonal
points lying in `D`. -/
lemma uB_integrand_contDiffOn {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ) {I : Set ℝ}
    (hI : ∀ s ∈ I, (s, s) ∈ D) :
    ContDiffOn ℝ k (fun s => 2 * partialV D r (s, s)) I := by
  have hsol := h.2.2.2.2.2.1
  have hr : ContDiffOn ℝ ((k : ℕ∞) + 1 : ℕ∞) r D := by
    have := hsol.2.2.2.1
    exact_mod_cast this
  have hdv : ContDiffOn ℝ (k : ℕ∞) (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := (k : ℕ∞)) hr hsol.2.1
  have hdv' : ContDiffOn ℝ k (partialV D r) D := by exact_mod_cast hdv
  exact contDiffOn_const.mul (hdv'.comp (contDiffOn_id.prodMk contDiffOn_id) hI)

/-- Graph node MG-BONDI-GAUGE as used at (the source node is
stated on `Δ_p`; the consumer uses it on `D⁺` "by the same argument", revision 6 N-2;
 exact fix). Setting: `(D, Ω², r, φ)` a `C^k` development (`k ≥ 2`, so `r ∈ C^{k+1}`),
`D⁺ ⊆ D` any past set in `T = T_R` (domain of dependence) with `∂_v r > 0` on `D⁺`; no bound
from MG-GEOM is used (the standing `Λ < 0` is used only for `∂_v r ≤ 1/2`, GT-08(c)).
Conclusions: `u_B(u) = ∫₀^u 2 ∂_v r(s,s) ds` has derivative `u_B' = 2 ∂_v r(u,u) ∈ (0,1]` at
every `u` with `(u,u) ∈ D⁺` (within that diagonal interval), and
`Φ(u,v) = (u_B(u), r(u,v))` is a `C^{k+1}` (hence `C³`) diffeomorphism of `D⁺ \ Γ` onto its
image, with all derivatives taken within the domain (one-sided convention) and the inverse the
set-theoretic `invFunOn`. -/
theorem mgBondiGaugeOnPositivePastSet {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    {Dp : Set (ℝ × ℝ)} (hDp : Dp ⊆ D)
    (hpast : ∀ p ∈ Dp, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ Dp)
    (hv : ∀ q ∈ Dp, 0 < partialV D r q) :
    (∀ u : ℝ, (u, u) ∈ Dp →
      HasDerivWithinAt (Mg155.uB D r) (2 * partialV D r (u, u)) {s : ℝ | (s, s) ∈ Dp} u ∧
      0 < 2 * partialV D r (u, u) ∧ 2 * partialV D r (u, u) ≤ 1) ∧
    let Φ : ℝ × ℝ → ℝ × ℝ := fun q => (Mg155.uB D r q.1, r q)
    BijOn Φ (Dp \ centerLine) (Φ '' (Dp \ centerLine)) ∧
      ContDiffOn ℝ (k + 1 : ℕ) Φ (Dp \ centerLine) ∧
      ContDiffOn ℝ (k + 1 : ℕ) (Function.invFunOn Φ (Dp \ centerLine))
        (Φ '' (Dp \ centerLine)) := by
  classical
  have hsol := h.2.2.2.2.2.1
  have hT := h.2.1
  set I : Set ℝ := {s : ℝ | (s, s) ∈ Dp} with hIdef
  have hI : ∀ s ∈ I, 0 ≤ s ∧ Icc 0 s ⊆ I := by
    intro s hs
    have hsT := hT (hDp hs)
    refine ⟨hsT.1, fun t ht => ?_⟩
    exact hpast (s, s) hs (t, t) ⟨ht.1, le_rfl, ht.2.trans hsT.2.2⟩ ht.2 ht.2
  have hID : ∀ s ∈ I, (s, s) ∈ D := fun s hs => hDp hs
  have hpos : ∀ s ∈ I, 0 < 2 * partialV D r (s, s) := fun s hs => by
    linarith [hv (s, s) hs]
  have hle : ∀ s ∈ I, 2 * partialV D r (s, s) ≤ 1 := fun s hs => by
    linarith [BpMon4.gt08_dvRadiusHalf h hΛ (hID s hs)]
  obtain ⟨hder, hmono, hsm, hinvg⟩ := integral_chart (k := k) (I := I)
    (h := fun s => 2 * partialV D r (s, s)) (g := Mg155.uB D r) rfl hI
    (uB_integrand_contDiffOn h hID) hpos
  refine ⟨fun u hu => ⟨hder u hu, hpos u hu, hle u hu⟩, ?_⟩
  intro Φ
  set S := Dp \ centerLine with hS
  have hq1 : ∀ q ∈ S, q.1 ∈ I := by
    intro q hq
    have hqT := hT (hDp hq.1)
    exact hpast q hq.1 (q.1, q.1) ⟨hqT.1, le_rfl, hqT.2.1.trans hqT.2.2⟩ le_rfl hqT.2.1
  have hr : ContDiffOn ℝ (k + 1 : ℕ) r D := hsol.2.2.2.1
  have hSpos : S ⊆ Gt36P.Chart.positiveBondiRegion D r :=
    fun q hq => ⟨hDp hq.1, hv q hq.1⟩
  have hchart := Gt36P.Chart.gt36_subregion_chart h hSpos
  have hBinj : InjOn (Gt36.bondiMap r) S := hchart.1.injOn
  have hleft : LeftInvOn (Function.invFunOn (Gt36.bondiMap r) S) (Gt36.bondiMap r) S :=
    hchart.2.1
  have hBi : ContDiffOn ℝ (k + 1 : ℕ) (Function.invFunOn (Gt36.bondiMap r) S)
      (Gt36.bondiMap r '' S) := hchart.2.2.2.2.1
  have hΦ : ContDiffOn ℝ (k + 1 : ℕ) Φ S :=
    (hsm.comp contDiffOn_fst (fun q hq => hq1 q hq)).prodMk (hr.mono (fun q hq => hDp hq.1))
  have hinj : InjOn Φ S := by
    intro q hq q' hq' heq
    have h1 : Mg155.uB D r q.1 = Mg155.uB D r q'.1 := congrArg Prod.fst heq
    have h2 : r q = r q' := congrArg Prod.snd heq
    have h3 : q.1 = q'.1 := hmono.injOn (hq1 q hq) (hq1 q' hq') h1
    exact hBinj hq hq' (Prod.ext h3 h2)
  refine ⟨⟨fun q hq => mem_image_of_mem Φ hq, hinj, surjOn_image Φ S⟩, hΦ, ?_⟩
  -- the inverse factors through the Bondi inverse and the inverse of `u_B`
  have hfst : ContDiffOn ℝ (k + 1 : ℕ)
      (fun y : ℝ × ℝ => Function.invFunOn (Mg155.uB D r) I y.1) (Φ '' S) := by
    refine hinvg.comp contDiffOn_fst ?_
    rintro _ ⟨q, hq, rfl⟩
    exact mem_image_of_mem _ (hq1 q hq)
  have hpair : ContDiffOn ℝ (k + 1 : ℕ)
      (fun y : ℝ × ℝ => (Function.invFunOn (Mg155.uB D r) I y.1, y.2)) (Φ '' S) :=
    hfst.prodMk contDiffOn_snd
  have hcomp : ∀ q ∈ S,
      (Function.invFunOn (Mg155.uB D r) I (Φ q).1, (Φ q).2) = Gt36.bondiMap r q := by
    intro q hq
    exact Prod.ext (hmono.injOn.leftInvOn_invFunOn (hq1 q hq)) rfl
  have hmaps : MapsTo (fun y : ℝ × ℝ => (Function.invFunOn (Mg155.uB D r) I y.1, y.2))
      (Φ '' S) (Gt36.bondiMap r '' S) := by
    rintro _ ⟨q, hq, rfl⟩
    show (Function.invFunOn (Mg155.uB D r) I (Φ q).1, (Φ q).2) ∈ _
    rw [hcomp q hq]
    exact mem_image_of_mem _ hq
  have hmain := hBi.comp hpair hmaps
  refine hmain.congr ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [hinj.leftInvOn_invFunOn hq]
  change q = Function.invFunOn (Gt36.bondiMap r) S
    (Function.invFunOn (Mg155.uB D r) I (Φ q).1, (Φ q).2)
  rw [hcomp q hq, hleft hq]

end CriticalCollapse.BondiGauge160
