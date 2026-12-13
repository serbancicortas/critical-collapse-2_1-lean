module

public import CriticalCollapse.Proofs.Ria279.C3PhiRectangleLimitSix
public import CriticalCollapse.Proofs.LocRi191.Quotients

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory CentreExt

/-- Graph node RIB-C3PHI, minimal-C3 integration (RI-GAPS-B L306–321):
rectangle transport and the continuous zero centre boundary term imply
the weighted third-jet bound on the entire closed source triangle. -/
theorem ribC3phi_triangle_weightedThird6 {r g G : ℝ × ℝ → ℝ} {u v d C : ℝ}
    (huv : u < v) (hv : v < 0) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hg : ContinuousOn g (centreTriangle u v))
    (hG : ContinuousOn G (centreTriangle u v ∩ {q : ℝ × ℝ | q.1 < q.2}))
    (hr : ContinuousOn r (centreTriangle u v))
    (hrgeo : ∀ q ∈ centreTriangle u v, (q.2-q.1)/4 ≤ r q)
    (hz : ∀ t ∈ Icc u v, g (t,t) = 0)
    (hb : ∀ q ∈ centreTriangle u v, q.1 < q.2 →
      |G q| ≤ C/Real.sqrt (r q)*(|q.1|^(d+1)*|q.2|^(-d-2)))
    (he : ∀ a b l h t : ℝ, a ≤ b → b < l → l < t → t < h →
      Icc a b ×ˢ Icc l h ⊆ centreTriangle u v →
      g (b,t)-g (a,t) = ∫ s in a..b, G (s,t)) :
    |g (u,v)| ≤ 8*C*Real.sqrt (r (u,v))*|u|^(d+1)*|v|^(-d-2) := by
  have hinner (t : ℝ) (ht : t ∈ Ioo u v) :
      |g (u,t)| ≤ 8*C*Real.sqrt (r (u,t))*|u|^(d+1)*|t|^(-d-2) := by
    have hseg (s : ℝ) (hs : s ∈ Icc u t) : (s,t) ∈ centreTriangle u v := ⟨hs.1,hs.2,ht.2.le⟩
    have hsc (s : ℝ) (hs : s ∈ Ioo u t) : (s,t) ∈ centreTriangle u v ∩ {q : ℝ × ℝ | q.1 < q.2} :=
      ⟨hseg s ⟨hs.1.le,hs.2.le⟩,hs.2⟩
    have hR : 0 ≤ r (u,t) := by linarith only [hrgeo (u,t) (hseg u ⟨le_rfl,ht.1.le⟩),ht.1]
    have hT : 0 ≤ |u|^(d+1)*|t|^(-d-2) := by positivity
    have hbound (s : ℝ) (hs : s ∈ Ioo u t) :
        |G (s,t)| ≤ C/Real.sqrt (r (s,t))*(|u|^(d+1)*|t|^(-d-2)) := by
      have hsu : |s| ≤ |u| := by
        rw [abs_of_neg (hs.2.trans (ht.2.trans hv)),abs_of_neg (ht.1.trans (ht.2.trans hv))]
        linarith only [hs.1]
      have hw := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg s) hsu (by linarith only [hd] : 0 ≤ d+1))
        (Real.rpow_nonneg (abs_nonneg t) (-d-2))
      exact (hb (s,t) (hsc s hs).1 hs.2).trans
        (mul_le_mul_of_nonneg_left hw (by positivity))
    have hid (b : ℝ) (hb : b ∈ Ico u t) : g (b,t)-g (u,t) = ∫ s in u..b, G (s,t) := by
      apply he u b ((b+t)/2) ((t+v)/2) t hb.1
        (by linarith only [hb.2]) (by linarith only [hb.2]) (by linarith only [ht.2])
      intro q hq
      exact ⟨hq.1.1,by linarith only [hq.1.2,hq.2.1,hb.2],by linarith only [hq.2.2,ht.2]⟩
    have hh := ribC3phi_weightedThird_of_rectangle6 ht.1 hR hC hT
      (hg.comp (by fun_prop) hseg) (hz t ⟨ht.1.le,ht.2.le⟩)
      (hG.comp (by fun_prop) hsc)
      (fun s hs => hrgeo (s,t) (hsc s hs).1)
      (by linarith only [hrgeo (u,t) (hseg u ⟨le_rfl,ht.1.le⟩)]) hbound hid
    simpa only [Function.comp_apply,mul_assoc] using hh
  have hseg (t : ℝ) (ht : t ∈ Icc u v) : (u,t) ∈ centreTriangle u v := ⟨le_rfl,ht.1,ht.2⟩
  have hc1 : ContinuousOn (fun t => |g (u,t)|) (Icc u v) := (hg.comp (by fun_prop) hseg).abs
  have hc2 : ContinuousOn (fun t => 8*C*Real.sqrt (r (u,t))*|u|^(d+1)*|t|^(-d-2)) (Icc u v) := by
    have hnorm : ContinuousOn (fun t : ℝ => |t|^(-d-2)) (Icc u v) :=
      continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')
    exact (((hr.comp (by fun_prop) hseg).sqrt.const_mul (8*C)).mul continuousOn_const).mul hnorm
  have hcl : closure (Ioo u v) = Icc u v := closure_Ioo huv.ne
  exact le_on_closure hinner (by simpa only [hcl] using hc1)
    (by simpa only [hcl] using hc2) (by rw [hcl]; exact ⟨huv.le,le_rfl⟩)

end CriticalCollapse.Ria279
