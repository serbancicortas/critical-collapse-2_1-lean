module

public import CriticalCollapse.Proofs.Riabc272.RegionRegular
public import CriticalCollapse.Proofs.Riasm275.Trace

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Ri211 Riabc272 Riasm275 CentreExt

/-- Graph node P:main-proposition-region-i#jets-and-smoothness
(arXiv v1 L.1177–1180; RI-GAPS-A L105–145): every centre point, including
u=u_in, lies on a nondegenerate closed centre interval with an outward
tube contained in the same Region I domain. This supplies the source
regular-centre geometry without an extension across the initial edge. -/
theorem regionI_centreTube {d K uIn t : ℝ} (hd : 0 ≤ d) (hK : 0 < K)
    (huIn : uIn < 0) (hP1 : K*|uIn|^(d+1) < 1)
    (ht : t ∈ Ico uIn 0) :
    ∃ b h : ℝ, t < b ∧ b < 0 ∧ 0 < h ∧
      (∀ s ∈ Icc t b, ∀ z ∈ Icc 0 h, (s,s+z) ∈ regionK d K uIn) := by
  have hU : 0 < |t| := abs_pos.mpr ht.2.ne
  have habs : |t| ≤ |uIn| := by
    rw [abs_of_neg ht.2,abs_of_neg huIn]
    linarith only [ht.1]
  have hsmall : K*|t|^(d+1) < 1 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) habs (by positivity)) hK.le).trans_lt hP1
  let v := -(K*|t|^(d+2))
  have hv : v < 0 := neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos hU _))
  have htv : t < v := by
    have hm := mul_lt_mul_of_pos_right hsmall hU
    have hex : |t|^(d+2) = |t|^(d+1)*|t| := by
      rw [show d+2 = (d+1)+1 by ring,Real.rpow_add hU,Real.rpow_one]
    have ha := abs_of_neg ht.2
    dsimp [v]
    rw [hex]
    nlinarith only [hm,ha]
  have hp : (t,v) ∈ regionK d K uIn := ⟨ht.1,ht.2,htv.le,le_rfl⟩
  have htri := riaEs_region_triangle hd hK hp
  refine ⟨(t+v)/2,(v-t)/2,by linarith,by linarith,by linarith,?_⟩
  intro s hs z hz
  apply htri
  exact ⟨hs.1,by linarith [hz.1],by linarith [hs.2,hz.2]⟩

end CriticalCollapse.Rij276
