module

public import CriticalCollapse.Proofs.Ria279.F2CentreFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-F2, B22 at Gamma (RI-GAPS-B L219–253):
E5 supplies the actual within-domain second forcing derivative bound
on the centre, without a stronger forcing regularity premise. -/
theorem ribF2_centre_source5 {Λ c K C uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (hp : ∀ p ∈ (regionK (c^2) K uIn), |partialV (regionK (c^2) K uIn) r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ (regionK (c^2) K uIn), |partialU (regionK (c^2) K uIn) r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2)) :
    let CG := 7*C+8*|Λ| *C^2
    let A := 4*CG+16*C
    let B := 4*CG+2*A
    let T := 1+32*C+4*A+A+B+(4*C+(3/2)*A)
    let L := (4/3)*T+4*T+4*T^2+2*|Λ| *C
    let J := (|Λ|/2)*(C*(1+L)+3*C/4)
    let CP := 2*C+(|Λ|/2)*C
    let CQ := 2*C+4*J
    let CF := CP+CQ+4*C
    let D := regionK (c^2) K uIn
    ∀ t, (t,t) ∈ D → |partialV D (partialV D (scalarForcing D r c)) (t,t)| ≤
      (CF/2)*|t|^(-1:ℝ) := by
  intro CG A B T L J CP CQ CF D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCP : 0 ≤ CP := by dsimp only [CP]; positivity
  have hCQ : 0 ≤ CQ := by dsimp only [CQ]; positivity
  have hCF : 0 ≤ CF := by dsimp only [CF]; positivity
  have H := c2phiMain_forcingV_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  let w := fun p : ℝ × ℝ => |p.1|^(c^2)*|p.2|^(-c^2-1)
  have hb (p : ℝ × ℝ) (hpD : p ∈ D) :
      |partialV D (scalarForcing D r c) p| ≤ CF*r p*w p := by
    have hh := H p hpD
    change |partialV D (scalarForcing D r c) p| ≤ CF*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) at hh
    change _ ≤ CF*r p*(|p.1|^(c^2)*|p.2|^(-c^2-1))
    simpa only [mul_assoc] using hh
  intro t ht
  have ht0 : |t| ≠ 0 := (abs_pos.mpr ht.2.1.ne).ne'
  have hw0 : 0 ≤ w (t,t) := mul_nonneg (Real.rpow_nonneg (abs_nonneg t) _) (Real.rpow_nonneg (abs_nonneg t) _)
  have hw1 : ContinuousAt (fun p : ℝ × ℝ => |p.1|^(c^2)) (t,t) :=
    continuous_fst.abs.continuousAt.rpow_const (Or.inl ht0)
  have hw2 : ContinuousAt (fun p : ℝ × ℝ => |p.2|^(-c^2-1)) (t,t) :=
    continuous_snd.abs.continuousAt.rpow_const (Or.inl ht0)
  have hw : ContinuousWithinAt w D (t,t) := (hw1.mul hw2).continuousWithinAt
  obtain ⟨b,h,htb,_hb,hh,htube⟩ := regionI_centreTube (sq_nonneg c) hK huIn hP1
    (show t ∈ Ico uIn 0 from ⟨ht.1,ht.2.1⟩)
  have hvertical : ∀ s ∈ Icc 0 h, (t,t+s) ∈ D :=
    fun s hsI => htube t ⟨le_rfl,htb.le⟩ s hsI
  have hr0 := (hΓ t ht).1
  have hgv : partialV D (scalarForcing D r c) (t,t) = 0 := by
    have hb0 := hb (t,t) ht
    rw [hr0,mul_zero,zero_mul] at hb0
    exact abs_nonpos_iff.mp hb0
  have hh' := ribF2_centre_derivative hh hCF hw0 hvertical
    (hs.2.2.2.1.differentiableOn (by norm_num) (t,t) ht) hw
    hr0 hgv (hΓ t ht).2.1 hb
  have hew : w (t,t) = |t|^(-1:ℝ) := by
    dsimp only [w]
    rw [← Real.rpow_add (abs_pos.mpr ht.2.1.ne)]
    congr 1
    ring
  rw [hew] at hh'
  exact hh'

end CriticalCollapse.Ria279
