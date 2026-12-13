module

public import CriticalCollapse.Proofs.Ria279.LapseRectangleTransport
public import CriticalCollapse.Proofs.LocRi191.Quotients

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology MeasureTheory DoubleNull CentreExt LocRi191

/-- Graph node RIB-LAPSE2, B20a (RI-GAPS-B L173–179):
a bounded outgoing derivative of the incoming forcing controls the
outgoing derivative of L relative to Gamma. The rectangle identity
extends to every boundary of the closed triangle by continuity. -/
theorem ribLapse2_triangle_transport_bound {D : Set (ℝ × ℝ)}
    {L Q : ℝ × ℝ → ℝ} {u w C : ℝ} (huw : u < w)
    (hD : UniqueDiffOn ℝ D) (hL : ContDiffOn ℝ 1 L D) (hQ : ContDiffOn ℝ 1 Q D)
    (hsub : centreTriangle u w ⊆ D) (he : EqOn (partialU D L) Q D)
    (hbound : ∀ q ∈ centreTriangle u w, |partialV D Q q| ≤ C) :
    ∀ v ∈ Icc u w,
      |partialV D L (u,v)-partialV D L (v,v)| ≤ C*(v-u) := by
  have hc := (contDiffOn_partialV (n := 0) hL hD).continuousOn
  have inner (t : ℝ) (ht : t ∈ Ico u w) :
      |partialV D L (u,t)-partialV D L (t,t)| ≤ C*(t-u) := by
    by_cases hut : u = t
    · simp only [← hut,sub_self,abs_zero,mul_zero,le_refl]
    have hut' : u < t := lt_of_le_of_ne ht.1 hut
    have hslice (b : ℝ) (hb : b ∈ Icc u t) : (b,t) ∈ D := hsub ⟨hb.1,hb.2,ht.2.le⟩
    have hbnd (b : ℝ) (hb : b ∈ Ico u t) :
        |partialV D L (u,t)-partialV D L (b,t)| ≤ C*(b-u) := by
      have hrect : Icc u b ×ˢ Icc ((b+t)/2) ((t+w)/2) ⊆ D := by
        intro q hq
        apply hsub
        exact ⟨hq.1.1,by linarith only [hq.1.2,hq.2.1,hb.2],
          by linarith only [hq.2.2,ht.2]⟩
      have hid := ribLapse2_rectangle_transport hb.1
        (show (b+t)/2 < t by linarith only [hb.2])
        (show t < (t+w)/2 by linarith only [ht.2]) hD hL hQ hrect he
      have hi : |∫ s in u..b, partialV D Q (s,t)| ≤ C*(b-u) := by
        have hh := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := u) (b := b) (f := fun s => partialV D Q (s,t)) (C := C) (by
            intro s hs
            rw [uIoc_of_le hb.1] at hs
            simpa only [Real.norm_eq_abs] using hbound (s,t) ⟨hs.1.le,hs.2.trans hb.2.le,ht.2.le⟩)
        rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb.1)] at hh
        exact hh
      rw [abs_sub_comm, hid]
      exact hi
    have hcl : closure (Ico u t) = Icc u t := closure_Ico hut'.ne
    have hc1 : ContinuousOn (fun b => |partialV D L (u,t)-partialV D L (b,t)|) (Icc u t) :=
      (continuousOn_const.sub (hc.comp (by fun_prop) hslice)).abs
    have hc2 : ContinuousOn (fun b => C*(b-u)) (Icc u t) := by fun_prop
    exact le_on_closure hbnd (by simpa only [hcl] using hc1)
      (by simpa only [hcl] using hc2) (by rw [hcl]; exact ⟨hut'.le,le_rfl⟩)
  have hslice (v : ℝ) (hv : v ∈ Icc u w) : (u,v) ∈ D := hsub ⟨le_rfl,hv.1,hv.2⟩
  have hdiag (v : ℝ) (hv : v ∈ Icc u w) : (v,v) ∈ D := hsub ⟨hv.1,le_rfl,hv.2⟩
  have hc1 : ContinuousOn (fun v => |partialV D L (u,v)-partialV D L (v,v)|) (Icc u w) :=
    ((hc.comp (by fun_prop) hslice).sub (hc.comp (by fun_prop) hdiag)).abs
  have hc2 : ContinuousOn (fun v => C*(v-u)) (Icc u w) := by fun_prop
  have hcl : closure (Ico u w) = Icc u w := closure_Ico huw.ne
  intro v hv
  exact le_on_closure inner (by simpa only [hcl] using hc1)
    (by simpa only [hcl] using hc2) (by simpa only [hcl] using hv)

end CriticalCollapse.Ria279
