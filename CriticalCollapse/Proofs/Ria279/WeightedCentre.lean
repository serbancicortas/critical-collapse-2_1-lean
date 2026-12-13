module

public import CriticalCollapse.Proofs.Rij276.CentreWeighted
public import CriticalCollapse.Proofs.LocRi191.Quotients

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull CentreExt LocRi191 Rij276

/-- Graph node P:main-proposition-region-i#c1-phi-estimates
(arXiv v1 L.1192): cancellation in the first weighted derivative after the
source scalar error has its double zero at the centre. -/
theorem weightedCentre_algebra {R S x B H v : ℝ} (hR : R ≠ 0) (hS : S ≠ 0)
    (hSq : S^2 = x*R) :
    S*(x*B)+v*(x^2*H)/(2*S) = (S*(B+v*H/(2*R)))*x := by
  field_simp
  linear_combination -(x*v*H)*hSq

/-- Graph node P:main-proposition-region-i#c1-phi-estimates
(arXiv v1 L.1192, centre interpretation; RIA-IE factorization L192): the
mixed weighted scalar derivative is zero on Gamma. The inner derivative
is within the original domain, and the outer derivative is also within
that domain. A compact contained triangle suffices even at the initial
centre point; no global differentiability extension is assumed. -/
theorem weightedCentre_mixed_zero {D : Set (ℝ × ℝ)} {u v : ℝ}
    (huv : u < v) {r f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : centreTriangle u v ⊆ D)
    (hz : ∀ t ∈ Icc u v, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
      f (t,t) = 0 ∧ partialV D f (t,t) = 0)
    (hpos : ∀ q ∈ centreTriangle u v, q.1 < q.2 → 0 < r q)
    {t : ℝ} (ht : t ∈ Icc u v) :
    partialU D (partialV D (fun q => Real.sqrt (r q)*f q)) (t,t) = 0 := by
  let T := centreTriangle u v
  have hpT : (t,t) ∈ T := ⟨ht.1,le_rfl,ht.2⟩
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_centreTriangle huv
  obtain ⟨R,hR,hReq,hRc⟩ := riaIe_factor_first hD (hr.of_le (by norm_num)) hsub
    (fun s hs => (hz s hs).1)
  obtain ⟨B,hB,hBeq,_⟩ := riaIe_factor_first hD (contDiffOn_partialV (n := 1) hf hD) hsub
    (fun s hs => (hz s hs).2.2.2)
  obtain ⟨H,hH,hHeq⟩ := riaIe_factor_second hD hf hsub
    (fun s hs => ⟨(hz s hs).2.2.1,(hz s hs).2.2.2⟩)
  have hRp : ∀ q ∈ T, 0 < R q := by
    intro q hq
    by_cases he : q.1 = q.2
    · have eq : q = (q.1,q.1) := Prod.ext rfl he.symm
      rw [eq,hRc q.1 ⟨hq.1,hq.2.1.trans hq.2.2⟩,(hz q.1 ⟨hq.1,hq.2.1.trans hq.2.2⟩).2.1]
      norm_num
    · have hh := hpos q hq (lt_of_le_of_ne hq.2.1 he)
      rw [hReq q hq] at hh
      exact (mul_pos_iff.mp hh).resolve_right (by intro h; linarith only [h.1,hq.2.1]) |>.2
  let K := fun q => B q+partialV D r q*H q/(2*R q)
  have hK : ContinuousOn K T := hB.continuousOn.add
    ((((contDiffOn_partialV (n := 1) hr hD).continuousOn.mono hsub).mul hH.continuousOn).div
      (continuousOn_const.mul hR.continuousOn) (fun q hq => mul_ne_zero (by norm_num) (hRp q hq).ne'))
  let A := partialV D (fun q => Real.sqrt (r q)*f q)
  have he : EqOn A (fun q => (Real.sqrt (r q)*K q)*(q.2-q.1)) T := by
    intro q hq
    have hzero : r q = 0 → f q = 0 := by
      intro hr0
      by_cases hdg : q.1 = q.2
      · have eq : q = (q.1,q.1) := Prod.ext rfl hdg.symm
        rw [eq]
        exact (hz q.1 ⟨hq.1,hq.2.1.trans hq.2.2⟩).2.2.1
      · exact ((hpos q hq (lt_of_le_of_ne hq.2.1 hdg)).ne' hr0).elim
    rw [show A q = _ from sqrtProduct_partialV hD (hr.of_le (by norm_num))
      (hf.of_le (by norm_num)) (hsub hq) hzero]
    rw [hBeq q hq,hHeq q hq]
    by_cases hdg : q.1 = q.2
    · have eq : q = (q.1,q.1) := Prod.ext rfl hdg.symm
      have hr0 : r q = 0 := by rw [eq]; exact (hz q.1 ⟨hq.1,hq.2.1.trans hq.2.2⟩).1
      simp only [← hdg,sub_self,hr0,Real.sqrt_zero,mul_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero]
    · have hrp := hpos q hq (lt_of_le_of_ne hq.2.1 hdg)
      have hSq : (Real.sqrt (r q))^2 = (q.2-q.1)*R q := (Real.sq_sqrt hrp.le).trans (hReq q hq)
      exact weightedCentre_algebra (hRp q hq).ne' (Real.sqrt_pos.mpr hrp).ne' hSq
  have hlim : Tendsto (fun q => Real.sqrt (r q)*K q) (𝓝[T] (t,t)) (𝓝 0) := by
    simpa only [Pi.mul_def,(hz t ht).1,Real.sqrt_zero,zero_mul] using
      (((hr.continuousOn _ (hsub hpT)).mono hsub).sqrt.mul (hK _ hpT)).tendsto
  have hlo : (fun q => Real.sqrt (r q)*K q) =o[𝓝[T] (t,t)] (fun _ => (1:ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 hlim
  have hgap : DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => q.2-q.1) T (t,t) := by fun_prop
  have hbig : (fun q : ℝ × ℝ => q.2-q.1) =O[𝓝[T] (t,t)] (fun q => q-(t,t)) := by
    simpa only [sub_self,sub_zero] using hgap.isBigO_sub
  have hprod := hlo.smul_isBigO hbig
  have hder : HasFDerivWithinAt (fun q => (Real.sqrt (r q)*K q)*(q.2-q.1))
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) T (t,t) := by
    apply HasFDerivWithinAt.of_isLittleO
    simpa only [sub_self,mul_zero,zero_apply,sub_zero,smul_eq_mul,one_smul] using hprod
  have hAder : HasFDerivWithinAt A (0 : (ℝ × ℝ) →L[ℝ] ℝ) T (t,t) := hder.congr' he hpT
  by_cases hAd : DifferentiableWithinAt ℝ A D (t,t)
  · rw [← Model2.partialU_subset hsub hT hpT hAd,
      partialU_eq_of_hasFDerivWithinAt hAder (hT _ hpT)]
    simp only [zero_apply]
  · change fderivWithin ℝ A D (t,t) (1,0) = 0
    rw [fderivWithin_zero_of_not_differentiableWithinAt hAd]
    simp only [zero_apply]

end CriticalCollapse.Ria279
