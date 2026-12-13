module

public import CriticalCollapse.Proofs.Ri211.EnergyFinite

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt LocRi191 Ri211

/-- Graph node C2PHI-E, Lemma 2.3a (C2PHI-I L186–198): on a fixed
compact centre triangle the energy has a finite r^5 coefficient. The two
scalar first derivatives and their outgoing derivatives vanish on Gamma,
exactly the consumed scalar two-jet clauses of C2PHI-JET. The qualitative
coefficient may depend on the fixed solution; it is used only for finiteness. -/
theorem c2phiE_fifthEnergy_finite {D : Set (ℝ × ℝ)} {u v : ℝ}
    (_huv : u ≤ v) {f r : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 3 f D) (hsub : centreTriangle u v ⊆ D)
    (hzero : ∀ t ∈ Icc u v,
      partialU D f (t,t) = 0 ∧ partialV D f (t,t) = 0 ∧
      partialV D (partialU D f) (t,t) = 0 ∧ partialV D (partialV D f) (t,t) = 0)
    (hrad : ∀ q ∈ centreTriangle u v, (q.2-q.1)/4 ≤ r q) :
    ∃ B > 0, ∀ q ∈ centreTriangle u v, energy D f q ≤ B*(r q)^5 := by
  have hA : ContDiffOn ℝ 2 (partialU D f) D := contDiffOn_partialU (n := 2) hf hD
  have hB : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV (n := 2) hf hD
  obtain ⟨A,hAc,hAe⟩ := riaIe_factor_second hD hA hsub
    (fun t ht => ⟨(hzero t ht).1,(hzero t ht).2.2.1⟩)
  obtain ⟨B,hBc,hBe⟩ := riaIe_factor_second hD hB hsub
    (fun t ht => ⟨(hzero t ht).2.1,(hzero t ht).2.2.2⟩)
  obtain ⟨MA,hMA⟩ := (riaIe_triangle_compact u v).exists_bound_of_continuousOn hAc.continuousOn
  obtain ⟨MB,hMB⟩ := (riaIe_triangle_compact u v).exists_bound_of_continuousOn hBc.continuousOn
  let M := |MA|+|MB|+1
  have hM : 0 < M := by dsimp [M]; positivity
  have hAb : ∀ p ∈ centreTriangle u v, |A p| ≤ M := by
    intro p hp
    have hh : |A p| ≤ MA := by simpa only [Real.norm_eq_abs] using hMA p hp
    dsimp [M]
    linarith only [hh,le_abs_self MA,abs_nonneg MB]
  have hBb : ∀ p ∈ centreTriangle u v, |B p| ≤ M := by
    intro p hp
    have hh : |B p| ≤ MB := by simpa only [Real.norm_eq_abs] using hMB p hp
    dsimp [M]
    linarith only [hh,le_abs_self MB,abs_nonneg MA]
  refine ⟨2*M^2*(4:ℝ)^5+1,by positivity,?_⟩
  intro q hq
  let gap := q.2-q.1
  have hgap : 0 ≤ gap := sub_nonneg.mpr hq.2.1
  have hr : 0 ≤ r q := by linarith only [hrad q hq,hgap]
  have hQ : centreTriangle q.1 q.2 ⊆ centreTriangle u v := fun p hp =>
    ⟨hq.1.trans hp.1,hp.2.1,hp.2.2.trans hq.2.2⟩
  have hbound : ∀ p ∈ centreTriangle q.1 q.2,
      (partialU D f p)^2 ≤ M^2*gap^4 ∧ (partialV D f p)^2 ≤ M^2*gap^4 := by
    intro p hp
    have hpg : 0 ≤ p.2-p.1 := sub_nonneg.mpr hp.2.1
    have hpg' : p.2-p.1 ≤ gap := by dsimp [gap]; linarith only [hp.1,hp.2.2]
    have hsq : (p.2-p.1)^2 ≤ gap^2 := pow_le_pow_left₀ hpg hpg' 2
    have ha : |partialU D f p| ≤ M*gap^2 := by
      rw [hAe p (hQ hp),abs_mul,abs_pow,abs_of_nonneg hpg]
      have h₁ := mul_le_mul_of_nonneg_left (hAb p (hQ hp)) (sq_nonneg (p.2-p.1))
      have h₂ := mul_le_mul_of_nonneg_left hsq hM.le
      nlinarith only [h₁,h₂]
    have hb : |partialV D f p| ≤ M*gap^2 := by
      rw [hBe p (hQ hp),abs_mul,abs_pow,abs_of_nonneg hpg]
      have h₁ := mul_le_mul_of_nonneg_left (hBb p (hQ hp)) (sq_nonneg (p.2-p.1))
      have h₂ := mul_le_mul_of_nonneg_left hsq hM.le
      nlinarith only [h₁,h₂]
    have ha2 := pow_le_pow_left₀ (abs_nonneg (partialU D f p)) ha 2
    have hb2 := pow_le_pow_left₀ (abs_nonneg (partialV D f p)) hb 2
    rw [sq_abs] at ha2 hb2
    constructor <;> nlinarith only [ha2,hb2]
  have hcA : ContinuousOn (fun s : ℝ => (partialU D f (s,q.2))^2) (Icc q.1 q.2) :=
    (hA.continuousOn.pow 2).comp (by fun_prop)
      (fun s hs => hsub (hQ ⟨hs.1,hs.2,le_rfl⟩))
  have hcB : ContinuousOn (fun t : ℝ => (partialV D f (q.1,t))^2) (Icc q.1 q.2) :=
    (hB.continuousOn.pow 2).comp (by fun_prop)
      (fun t ht => hsub (hQ ⟨le_rfl,ht.1,ht.2⟩))
  have hia := hcA.intervalIntegrable_of_Icc (μ := volume) hq.2.1
  have hib := hcB.intervalIntegrable_of_Icc (μ := volume) hq.2.1
  have hiA := intervalIntegral.integral_mono_on hq.2.1 hia intervalIntegrable_const
    (fun s hs => (hbound (s,q.2) ⟨hs.1,hs.2,le_rfl⟩).1)
  have hiB := intervalIntegral.integral_mono_on hq.2.1 hib intervalIntegrable_const
    (fun t ht => (hbound (q.1,t) ⟨le_rfl,ht.1,ht.2⟩).2)
  rw [intervalIntegral.integral_const] at hiA hiB
  simp only [smul_eq_mul] at hiA hiB
  have hE : energy D f q ≤ 2*M^2*gap^5 := by
    dsimp only [energy]
    dsimp only [gap] at hiA hiB ⊢
    nlinarith only [hiA,hiB]
  have hgapR : gap ≤ 4*r q := by linarith only [hrad q hq]
  have hp5 := pow_le_pow_left₀ hgap hgapR 5
  have hm := mul_le_mul_of_nonneg_left hp5 (show 0 ≤ 2*M^2 by positivity)
  rw [mul_pow] at hm
  have hpos5 : 0 ≤ (r q)^5 := pow_nonneg hr 5
  nlinarith only [hE,hm,hpos5]

end CriticalCollapse.Ria279
