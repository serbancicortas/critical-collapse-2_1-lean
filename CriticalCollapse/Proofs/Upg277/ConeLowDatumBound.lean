module

public import CriticalCollapse.Proofs.Cxt273.RestartDatum

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull YClass Rs264

/-- Graph node C3-UPG(iv), actual canonical low datum
: the source PERS area-radius representative
restricts to the actual closed restart cone and equals its canonical
datum there. Thus its low Y cap is inherited with coefficient one. -/
theorem c3Upg_coneDatum_yNorm_of_area_datum {Λ R α u a t M : ℝ}
    {d F : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hut : u < t) (hta : t ≤ a)
    (hS : ∀ v ∈ Icc u a, (u,v) ∈ D)
    (hv : ∀ v ∈ Icc u a, 0 < partialV D r (u,v))
    (hF : MemY α (r (u,a)) F) (hNorm : yNorm α (r (u,a)) F ≤ M)
    (hrep : ∀ v ∈ Icc u a, φ (u,v)=F (r (u,v))) :
    MemY α (r (u,t)) (coneDatum r φ u (t-u)) ∧
      yNorm α (r (u,t)) (coneDatum r φ u (t-u)) ≤ M := by
  let G := fun v => 2*r (u,v)
  have hS' : ∀ v ∈ Icc u (u+(a-u)), (u,v) ∈ D := by simpa only [add_sub_cancel] using hS
  have hv' : ∀ v ∈ Icc u (u+(a-u)), 0 < partialV D r (u,v) := by simpa only [add_sub_cancel] using hv
  have hA := gtCtRs_coneChart hdev (sub_pos.mpr (hut.trans_le hta)) hS' hv'
  have hGt : G t ≤ G a := hA.1.strictMonoOn.monotoneOn
    (by simpa only [add_sub_cancel] using (show t ∈ Icc u a from ⟨hut.le,hta⟩))
    (by simpa only [add_sub_cancel] using (show a ∈ Icc u a from ⟨(hut.trans_le hta).le,le_rfl⟩)) hta
  have hSt : ∀ v ∈ Icc u (u+(t-u)), (u,v) ∈ D := by
    intro v hv
    exact hS v ⟨hv.1,by simpa only [add_sub_cancel] using hv.2.trans (by simpa only [add_sub_cancel] using hta)⟩
  have hvt : ∀ v ∈ Icc u (u+(t-u)), 0 < partialV D r (u,v) := by
    intro v hv'
    exact hv v ⟨hv'.1,by simpa only [add_sub_cancel] using hv'.2.trans (by simpa only [add_sub_cancel] using hta)⟩
  have ht := gtCtRs_coneChart hdev (sub_pos.mpr hut) hSt hvt
  have hρ : 0 < r (u,t) := by simpa only [add_sub_cancel] using ht.2.2.1
  have hρa : r (u,t) ≤ r (u,a) := by change 2*r (u,t) ≤ 2*r (u,a) at hGt; linarith only [hGt]
  have hres := memY_restrict hF hρ hρa
  have himage : G '' Icc u t=Icc 0 (G t) := by
    have hg : ContDiffOn ℝ (3:ℕ) G (Icc u t) := by simpa only [G,add_sub_cancel] using ht.1.contDiffOn
    have hmono : MonotoneOn G (Icc u t) := by simpa only [G,add_sub_cancel] using ht.1.strictMonoOn.monotoneOn
    simpa only [show G u=0 from ht.2.1] using hg.continuousOn.image_Icc_of_monotoneOn hut.le hmono
  have heq : EqOn (coneDatum r φ u (t-u)) F (Icc 0 (r (u,t))) := by
    intro x hx
    have hxG : 2*x ∈ G '' Icc u t := by rw [himage]; exact ⟨by linarith only [hx.1],by dsimp [G]; linarith only [hx.2]⟩
    obtain ⟨v,hvS,hvG⟩ := hxG
    have hvr : r (u,v)=x := by change 2*r (u,v)=2*x at hvG; linarith only [hvG]
    rw [← hvr]
    exact (ht.2.2.2.2 v (by simpa only [add_sub_cancel] using hvS)).trans (hrep v ⟨hvS.1,hvS.2.trans hta⟩)
  exact ⟨Pers259.memY_congr hres.1 heq,by rw [Pers270.yNorm_congr heq]; exact hres.2.trans hNorm⟩

end CriticalCollapse.Upg277
