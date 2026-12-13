module

public import CriticalCollapse.Proofs.DsS3.Covariance
public import CriticalCollapse.Proofs.ZClass.Z1Z2

/-! # Geometry of the affine comparison in C3X-DS
Source: L.255–268. We compare whole sideways
pasts by a single affine map, combining the source's translation and dilation.
-/

@[expose] public section
namespace CriticalCollapse.DsS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.SideS3
  CriticalCollapse.ZClass

/-- Graph node C3X-DS (L.257): Euclidean distance satisfies the triangle inequality. -/
lemma zDist_triangle (x y z : ℝ × ℝ) : zDist x z ≤ zDist x y+zDist y z := by
  let v (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p.1,p.2]
  simpa [v,EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.dist_eq,zDist] using
    dist_triangle (v x) (v y) (v z)

/--: the affine coordinate map underlying `affineInput`. -/
def affinePoint (l c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (l*q.1,c+l*q.2)

/-- Graph node C3X-DS (L.257): affine coordinate changes send the sideways
past of a point into the sideways past of its image. -/
lemma affinePoint_past {ρ t l c : ℝ} (hl : 0 ≤ l) {q : ℝ × ℝ}
    (hq : q ∈ sideTriangle (t-ρ) (2*ρ)) :
    affinePoint l c q ∈ sideTriangle ((c+l*t)-l*ρ) (2*(l*ρ)) := by
  obtain ⟨hσ0,hσρ,htlo,hthi⟩ := hq
  change 0 ≤ l*q.1 ∧ l*q.1 ≤ 2*(l*ρ)/2 ∧
    c+l*t-l*ρ+l*q.1 ≤ c+l*q.2 ∧ c+l*q.2 ≤ c+l*t-l*ρ+2*(l*ρ)-l*q.1
  refine ⟨mul_nonneg hl hσ0,?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hσρ hl]
  · nlinarith [mul_le_mul_of_nonneg_left htlo hl]
  · nlinarith [mul_le_mul_of_nonneg_left hthi hl]

/-- Graph node C3X-DS (L.257): dilation around `(0,t)` moves every point of
Π(ρ,t) by at most `(λ-1)ρ`, in Euclidean distance. -/
lemma zDist_frozen_dilation {ρ t l : ℝ} (hl : 1 ≤ l) {q : ℝ × ℝ}
    (hq : q ∈ sideTriangle (t-ρ) (2*ρ)) :
    zDist (affinePoint l ((1-l)*t) q) q ≤ (l-1)*ρ := by
  have hσ : 0 ≤ q.1 ∧ q.1 ≤ ρ := ⟨hq.1,by linarith [hq.2.1]⟩
  have ht : |q.2-t| ≤ ρ-q.1 := abs_le.2 ⟨by linarith [hq.2.2.1],by linarith [hq.2.2.2]⟩
  have hs : q.1^2+(q.2-t)^2 ≤ ρ^2 := by
    have htsq := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at htsq
    nlinarith [mul_nonneg hσ.1 (sub_nonneg.mpr hσ.2)]
  have hρ : 0 ≤ ρ := hσ.1.trans hσ.2
  unfold zDist affinePoint
  have he : (l*q.1-q.1)^2+((1-l)*t+l*q.2-q.2)^2 =
      (l-1)^2*(q.1^2+(q.2-t)^2) := by ring
  rw [he]
  calc
    _ ≤ sqrt ((l-1)^2*ρ^2) := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
    _ = (l-1)*ρ := by rw [← mul_pow,Real.sqrt_sq (mul_nonneg (by linarith) hρ)]

/-- Graph node C3X-DS (L.257, L.262): combining translation and frozen-centre
dilation moves each input point by at most twice the output distance. -/
lemma zDist_affine_comparison {ρ R t T : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {q : ℝ × ℝ} (hq : q ∈ sideTriangle (t-ρ) (2*ρ)) :
    zDist (affinePoint (R/ρ) (T-(R/ρ)*t) q) q ≤ 2*zDist (ρ,t) (R,T) := by
  let l := R/ρ
  have hl : 1 ≤ l := (one_le_div hρ).2 hρR
  let q' := affinePoint l ((1-l)*t) q
  have hdil := zDist_frozen_dilation hl hq
  have htrans : zDist (affinePoint l (T-l*t) q) q' = |T-t| := by
    dsimp only [zDist,affinePoint,q']
    rw [sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,
      show T-l*t+l*q.2-((1-l)*t+l*q.2) = T-t by ring,Real.sqrt_sq_eq_abs]
  have hr : (l-1)*ρ = R-ρ := by dsimp [l]; field_simp
  have h1 : R-ρ ≤ zDist (ρ,t) (R,T) := by
    have h := abs_fst_sub_le_zDist (ρ,t) (R,T)
    dsimp only at h
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hρR)] at h
    exact h
  have h2 : |T-t| ≤ zDist (ρ,t) (R,T) := by
    simpa only [abs_sub_comm] using abs_snd_sub_le_zDist (ρ,t) (R,T)
  calc
    _ ≤ zDist (affinePoint l (T-l*t) q) q'+zDist q' q := zDist_triangle _ _ _
    _ ≤ |T-t|+(l-1)*ρ := add_le_add (le_of_eq htrans) hdil
    _ ≤ _ := by rw [hr]; linarith

end CriticalCollapse.DsS3
