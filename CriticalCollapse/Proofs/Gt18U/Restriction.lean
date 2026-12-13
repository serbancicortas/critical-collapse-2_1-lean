module

public import CriticalCollapse.Proofs.Gt18U.Bounds

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set DoubleNull Gt18p

/-- Graph node GT-18p (GENERAL-THEORY L.1214): explicit C² sup
bounds survive restriction, with all four second derivatives interpreted within
the smaller triangle, including its new boundary. -/
theorem C2Bound.restrict {d a K : ℝ} (ha : 0 < a) (had : a ≤ d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (CentreExt.centreTriangle 0 d))
    (hb : C2Bound (CentreExt.centreTriangle 0 d) K f) :
    C2Bound (CentreExt.centreTriangle 0 a) K f := by
  let D := CentreExt.centreTriangle 0 d
  let Q := CentreExt.centreTriangle 0 a
  have hsub : Q ⊆ D := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have hD := CentreExt.uniqueDiffOn_centreTriangle (ha.trans_le had)
  have hQ := CentreExt.uniqueDiffOn_centreTriangle ha
  have hd := hf.differentiableOn (by norm_num)
  have eU : EqOn (partialU Q f) (partialU D f) Q :=
    fun p hp => Model2.partialU_subset hsub hQ hp (hd p (hsub hp))
  have eV : EqOn (partialV Q f) (partialV D f) Q :=
    fun p hp => Model2.partialV_subset hsub hQ hp (hd p (hsub hp))
  have hu := (contDiffOn_partialU (n := 1) hf hD).differentiableOn (by norm_num)
  have hv := (contDiffOn_partialV (n := 1) hf hD).differentiableOn (by norm_num)
  refine ⟨(fun p hp => hb.value p (hsub hp)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; rw [eU hp]; exact hb.du p (hsub hp)
  · intro p hp; rw [eV hp]; exact hb.dv p (hsub hp)
  · intro p hp
    rw [partialU_congr eU hp, Model2.partialU_subset hsub hQ hp (hu p (hsub hp))]
    exact hb.duu p (hsub hp)
  · intro p hp
    rw [partialU_congr eV hp, Model2.partialU_subset hsub hQ hp (hv p (hsub hp))]
    exact hb.duv p (hsub hp)
  · intro p hp
    rw [partialV_congr eU hp, Model2.partialV_subset hsub hQ hp (hu p (hsub hp))]
    exact hb.dvu p (hsub hp)
  · intro p hp
    rw [partialV_congr eV hp, Model2.partialV_subset hsub hQ hp (hv p (hsub hp))]
    exact hb.dvv p (hsub hp)

end CriticalCollapse.Gt18U
