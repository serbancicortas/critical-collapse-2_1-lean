module

public import CriticalCollapse.Proofs.Eps290.ExteriorLapse
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.Eps290
open Set

/-- Source main-2026-12-04.tex L2311–2328: the Raychaudhuri quotient
on an arbitrary outgoing-coordinate domain. -/
noncomputable def raychaudhuriCoefficient (S : Set ℝ) (eps : ℝ) (r phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  (derivWithin (derivWithin r S) S x +
    r x * ((1 - eps) * derivWithin phi S x)^2) / derivWithin r S x

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#overlap-consistency
(source L2303, L2326): covariance of the Raychaudhuri quotient under an
outgoing chart change. All smoothness and derivatives are within the two
source coordinate domains. -/
theorem raychaudhuriCoefficient_change {S T : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hT : UniqueDiffOn ℝ T) (eps : ℝ) {r phi kappa : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r T) (hphi : ContDiffOn ℝ 1 phi T)
    (hk : ContDiffOn ℝ 2 kappa S) (hmap : MapsTo kappa S T)
    (hrv : ∀ x ∈ S, derivWithin r T (kappa x) ≠ 0)
    (hkv : ∀ x ∈ S, derivWithin kappa S x ≠ 0) :
    ∀ x ∈ S,
      raychaudhuriCoefficient S eps (r ∘ kappa) (phi ∘ kappa) x =
        derivWithin (derivWithin kappa S) S x / derivWithin kappa S x +
          derivWithin kappa S x * raychaudhuriCoefficient T eps r phi (kappa x) := by
  have hr1 : DifferentiableOn ℝ r T := hr.differentiableOn (by norm_num)
  have hp1 : DifferentiableOn ℝ phi T := hphi.differentiableOn (by norm_num)
  have hk1 : DifferentiableOn ℝ kappa S := hk.differentiableOn (by norm_num)
  have hrd : ContDiffOn ℝ 1 (derivWithin r T) T := hr.derivWithin hT (by norm_num)
  have hkd : ContDiffOn ℝ 1 (derivWithin kappa S) S := hk.derivWithin hS (by norm_num)
  have hdr : ∀ x ∈ S, derivWithin (r ∘ kappa) S x =
      derivWithin r T (kappa x) * derivWithin kappa S x := by
    intro x hx
    exact ((hr1 (kappa x) (hmap hx)).hasDerivWithinAt.comp x
      (hk1 x hx).hasDerivWithinAt hmap).derivWithin (hS x hx)
  have hdp : ∀ x ∈ S, derivWithin (phi ∘ kappa) S x =
      derivWithin phi T (kappa x) * derivWithin kappa S x := by
    intro x hx
    exact ((hp1 (kappa x) (hmap hx)).hasDerivWithinAt.comp x
      (hk1 x hx).hasDerivWithinAt hmap).derivWithin (hS x hx)
  intro x hx
  have hprod := (((hrd.differentiableOn (by norm_num) (kappa x) (hmap hx)).hasDerivWithinAt.comp x
    (hk1 x hx).hasDerivWithinAt hmap).mul
      (hkd.differentiableOn (by norm_num) x hx).hasDerivWithinAt).derivWithin (hS x hx)
  have hdr2 : derivWithin (derivWithin (r ∘ kappa) S) S x =
      (derivWithin (derivWithin r T) T (kappa x) * derivWithin kappa S x) *
        derivWithin kappa S x +
      derivWithin r T (kappa x) * derivWithin (derivWithin kappa S) S x := by
    rw [derivWithin_congr hdr (hdr x hx)]
    exact hprod
  unfold raychaudhuriCoefficient
  rw [hdr2, hdr x hx, hdp x hx]
  dsimp only [Function.comp_apply]
  field_simp [hrv x hx, hkv x hx]
  ring

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#overlap-consistency
(source L2326): two positive squared lapse traces with the same logarithmic
Raychaudhuri derivative and the matching initial value agree throughout a
half-open overlap. No extension across its excluded endpoint is assumed. -/
theorem positiveLapse_unique_on_overlap {a b : ℝ} {q f g : ℝ → ℝ}
    (hf : ∀ x ∈ Ico a b, 0 < f x) (hg : ∀ x ∈ Ico a b, 0 < g x)
    (hfd : ∀ x ∈ Ico a b, HasDerivWithinAt (fun t => Real.log (f t)) (q x) (Ico a b) x)
    (hgd : ∀ x ∈ Ico a b, HasDerivWithinAt (fun t => Real.log (g t)) (q x) (Ico a b) x)
    (hbase : f a = g a) : EqOn f g (Ico a b) := by
  intro x hx
  have hsub : Icc a x ⊆ Ico a b := fun t ht => ⟨ht.1, ht.2.trans_lt hx.2⟩
  have heq : ∀ t ∈ Icc a x, Real.log (f t) = Real.log (g t) := by
    apply eq_of_has_deriv_right_eq (f' := q)
    · intro t ht
      exact (hfd t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Ico_mem_nhdsGE_of_mem (hsub (Ico_subset_Icc_self ht)))
    · intro t ht
      exact (hgd t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Ico_mem_nhdsGE_of_mem (hsub (Ico_subset_Icc_self ht)))
    · exact fun t ht => ((hfd t (hsub ht)).mono hsub).continuousWithinAt
    · exact fun t ht => ((hgd t (hsub ht)).mono hsub).continuousWithinAt
    · rw [hbase]
  exact Real.log_injOn_pos (hf x hx) (hg x hx) (heq x ⟨hx.1, le_rfl⟩)

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#overlap-consistency
(source L2303, L2326): the lapse prescribed in the new chart equals the
Jacobian times the lapse in the old chart. The two logarithmic equations
are the source equations, rather than an assumed transformed-lapse equation. -/
theorem nonCollapsingDataOnUEpsilonDefinition_overlapConsistency_of_chart
    {a b c d : ℝ} (eps : ℝ) {r phi kappa f g : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (Ico a b)) (hphi : ContDiffOn ℝ 1 phi (Ico a b))
    (hk : ContDiffOn ℝ 2 kappa (Ico c d)) (hmap : MapsTo kappa (Ico c d) (Ico a b))
    (hrv : ∀ x ∈ Ico c d, derivWithin r (Ico a b) (kappa x) ≠ 0)
    (hJ : ∀ x ∈ Ico c d, 0 < derivWithin kappa (Ico c d) x)
    (hf : ∀ x ∈ Ico a b, 0 < f x) (hg : ∀ x ∈ Ico c d, 0 < g x)
    (hfd : ∀ x ∈ Ico a b, HasDerivWithinAt (fun t => Real.log (f t))
      (raychaudhuriCoefficient (Ico a b) eps r phi x) (Ico a b) x)
    (hgd : ∀ x ∈ Ico c d, HasDerivWithinAt (fun t => Real.log (g t))
      (raychaudhuriCoefficient (Ico c d) eps (r ∘ kappa) (phi ∘ kappa) x) (Ico c d) x)
    (hbase : g c = derivWithin kappa (Ico c d) c * f (kappa c)) :
    ∀ x ∈ Ico c d, g x = derivWithin kappa (Ico c d) x * f (kappa x) := by
  let S := Ico c d
  let T := Ico a b
  let J := derivWithin kappa S
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Ico c d
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Ico a b
  have hkd : ContDiffOn ℝ 1 J S := hk.derivWithin hS (by norm_num)
  have hcov := raychaudhuriCoefficient_change hS hT eps hr hphi hk hmap hrv
    (fun x hx => (hJ x hx).ne')
  apply positiveLapse_unique_on_overlap hg
    (fun x hx => mul_pos (hJ x hx) (hf _ (hmap hx))) hgd _ hbase
  intro x hx
  have hdJ := ((hkd.differentiableOn (by norm_num) x hx).hasDerivWithinAt).log (hJ x hx).ne'
  have hdf := (hfd (kappa x) (hmap hx)).comp x
    (hk.differentiableOn (by norm_num) x hx).hasDerivWithinAt hmap
  have heq : ∀ y ∈ S,
      Real.log (J y * f (kappa y)) = Real.log (J y) + Real.log (f (kappa y)) := by
    intro y hy
    exact Real.log_mul (hJ y hy).ne' (hf _ (hmap hy)).ne'
  have hh := (hdJ.add hdf).congr (fun y hy => heq y hy) (heq x hx)
  convert hh using 1
  rw [hcov x hx]
  dsimp [J]
  ring

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#overlap-consistency
(source L2303, L2326): domain and derivative facts for the exact paper
coordinate v=-|V|^(2n), represented by its polynomial on V<0. -/
theorem inverseOutgoingChart_on_overlap {n : ℕ} (hn : 1 ≤ n) {a VC : ℝ}
    (_hVC : VC < 0) (hstart : a ≤ GammaCe.inverseOutgoingChart n VC) :
    ContDiffOn ℝ 2 (GammaCe.inverseOutgoingChart n) (Ico VC 0) ∧
    MapsTo (GammaCe.inverseOutgoingChart n) (Ico VC 0) (Ico a 0) ∧
    (∀ V ∈ Ico VC 0,
      derivWithin (GammaCe.inverseOutgoingChart n) (Ico VC 0) V = GammaCe.outgoingJacobian n V ∧
      0 < derivWithin (GammaCe.inverseOutgoingChart n) (Ico VC 0) V) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold GammaCe.inverseOutgoingChart
    fun_prop
  · intro V hV
    unfold GammaCe.inverseOutgoingChart at hstart ⊢
    constructor
    · apply hstart.trans
      apply neg_le_neg
      have h1 : 0 ≤ -V := by linarith [hV.2]
      have h2 : -V ≤ -VC := by linarith [hV.1]
      exact pow_le_pow_left₀ h1 h2 _
    · exact neg_neg_of_pos (pow_pos (by linarith [hV.2]) _)
  · intro V hV
    have he := (GammaCe.inverseOutgoingChart_hasDerivAt n V).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ico VC 0 V hV)
    exact ⟨he, he.symm ▸ GammaCe.outgoingJacobian_pos hn hV.2⟩

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#overlap-consistency
(source L2326): the Raychaudhuri quotient restricts to a smaller coordinate
domain with unique within-derivatives. -/
theorem raychaudhuriCoefficient_restrict {S T : Set ℝ} (hsub : S ⊆ T)
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T) (eps : ℝ) {r phi : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r T) (hphi : ContDiffOn ℝ 1 phi T) :
    EqOn (raychaudhuriCoefficient S eps r phi) (raychaudhuriCoefficient T eps r phi) S := by
  have hdr : EqOn (derivWithin r S) (derivWithin r T) S := by
    intro x hx
    exact derivWithin_subset hsub (hS x hx) (hr.differentiableOn (by norm_num) x (hsub hx))
  have hdp : EqOn (derivWithin phi S) (derivWithin phi T) S := by
    intro x hx
    exact derivWithin_subset hsub (hS x hx) (hphi.differentiableOn (by norm_num) x (hsub hx))
  have hrd : ContDiffOn ℝ 1 (derivWithin r T) T := hr.derivWithin hT (by norm_num)
  intro x hx
  have hdd : derivWithin (derivWithin r S) S x = derivWithin (derivWithin r T) T x := by
    rw [derivWithin_congr hdr (hdr hx)]
    exact derivWithin_subset hsub (hS x hx)
      (hrd.differentiableOn (by norm_num) x (hsub hx))
  simp only [raychaudhuriCoefficient, hdd, hdr hx, hdp hx]

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#overlap-consistency
(source L2326): agreeing coordinate traces have agreeing within-domain
Raychaudhuri quotients, including the second radius derivative. -/
theorem raychaudhuriCoefficient_congr {S : Set ℝ} (eps : ℝ) {r r' phi phi' : ℝ → ℝ}
    (hr : EqOn r r' S) (hp : EqOn phi phi' S) :
    EqOn (raychaudhuriCoefficient S eps r phi) (raychaudhuriCoefficient S eps r' phi') S := by
  have hdr : EqOn (derivWithin r S) (derivWithin r' S) S :=
    fun x hx => derivWithin_congr hr (hr hx)
  have hdp : EqOn (derivWithin phi S) (derivWithin phi' S) S :=
    fun x hx => derivWithin_congr hp (hp hx)
  intro x hx
  have hdd := derivWithin_congr hdr (hdr hx)
  simp only [raychaudhuriCoefficient, hdd, hdr hx, hdp hx, hr hx]

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#overlap-consistency
(source L2303, L2311–2328): the original half-open and exterior closed-interval
ODE solutions agree under the exact paper chart. Smoothness is imposed only
on the source domains, and the chart identities are undifferentiated data. -/
theorem nonCollapsingDataOnUEpsilonDefinition_overlapConsistency
    {n : ℕ} (hn : 1 ≤ n) {a VC V0 eps : ℝ} (hVC : VC < 0) (hV0 : 0 ≤ V0)
    (hstart : a ≤ GammaCe.inverseOutgoingChart n VC)
    {r phi rBar phiBar f g : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (Ico a 0)) (hphi : ContDiffOn ℝ 1 phi (Ico a 0))
    (hrBar : ContDiffOn ℝ 2 rBar (Icc VC V0)) (hphiBar : ContDiffOn ℝ 1 phiBar (Icc VC V0))
    (hrmatch : ∀ V ∈ Ico VC 0, rBar V = r (GammaCe.inverseOutgoingChart n V))
    (hphimatch : ∀ V ∈ Ico VC 0, phiBar V = phi (GammaCe.inverseOutgoingChart n V))
    (hrv : ∀ v ∈ Ico a 0, 0 < derivWithin r (Ico a 0) v)
    (hf : ∀ v ∈ Ico a 0, 0 < f v) (hg : ∀ V ∈ Icc VC V0, 0 < g V)
    (hfd : ∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (f t))
      (interiorLapseCoefficient a eps r phi v) (Ico a 0) v)
    (hgd : ∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (g t))
      (exteriorLapseCoefficient VC V0 eps rBar phiBar V) (Icc VC V0) V)
    (hbase : g VC = GammaCe.outgoingJacobian n VC * f (GammaCe.inverseOutgoingChart n VC)) :
    ∀ V ∈ Ico VC 0, g V = 2 * (n : ℝ) * |V|^((2*n-1 : ℕ) : ℝ) *
      f (GammaCe.inverseOutgoingChart n V) := by
  have hsub : Ico VC 0 ⊆ Icc VC V0 := fun V hV => ⟨hV.1, hV.2.le.trans hV0⟩
  have hI : UniqueDiffOn ℝ (Icc VC V0) := uniqueDiffOn_Icc (hVC.trans_le hV0)
  have hS := uniqueDiffOn_Ico VC 0
  obtain ⟨hk, hmap, hJ⟩ := inverseOutgoingChart_on_overlap hn hVC hstart
  have hqres := raychaudhuriCoefficient_restrict hsub hS hI eps hrBar hphiBar
  have hqcon := raychaudhuriCoefficient_congr eps hrmatch hphimatch
  have hgd' : ∀ V ∈ Ico VC 0, HasDerivWithinAt (fun t => Real.log (g t))
      (raychaudhuriCoefficient (Ico VC 0) eps (r ∘ GammaCe.inverseOutgoingChart n)
        (phi ∘ GammaCe.inverseOutgoingChart n) V) (Ico VC 0) V := by
    intro V hV
    have h := (hgd V (hsub hV)).mono hsub
    change HasDerivWithinAt _ (raychaudhuriCoefficient (Icc VC V0) eps rBar phiBar V) _ _ at h
    rw [← hqres hV, hqcon hV] at h
    exact h
  have hbase' : g VC = derivWithin (GammaCe.inverseOutgoingChart n) (Ico VC 0) VC *
      f (GammaCe.inverseOutgoingChart n VC) := by
    rw [(hJ VC ⟨le_rfl, hVC⟩).1]
    exact hbase
  have he := nonCollapsingDataOnUEpsilonDefinition_overlapConsistency_of_chart eps hr hphi hk hmap
    (fun V hV => (hrv _ (hmap hV)).ne') (fun V hV => (hJ V hV).2) hf
    (fun V hV => hg V (hsub hV)) hfd hgd' hbase'
  intro V hV
  rw [he V hV, (hJ V hV).1, GammaCe.outgoingJacobian_sourceFormula n hV.2]

end CriticalCollapse.Eps290
