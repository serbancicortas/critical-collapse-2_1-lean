module

public import CriticalCollapse.Proofs.Bnc04d.ClosedJets
public import CriticalCollapse.Proofs.YClass.Basic

@[expose] public section
namespace CriticalCollapse.B05274
open scoped Pointwise
open Set Bnc04b Bnc04c Bnc04d GGGou2

/-- Graph node BNC09-05: every tangential incoming
jet is exactly the derivative of the prescribed shifted edge trace, using
within-interval derivatives at both endpoints. -/
theorem bnc0905_incoming_trace {c η : ℝ} (hη : 0 < η) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f (bncQuadrant c η)) :
    ∀ t ∈ Icc 0 η, ((partialV (bncQuadrant c η))^[n] f) (c,c+t) =
      iteratedDerivWithin n (fun s => f (c,c+s)) (Icc 0 η) t := by
  have hQ := (bnc0904_closed_calculus c hη).1
  have hc : c ∈ Icc (c-η) c := ⟨by linarith,le_rfl⟩
  have himage : c +ᵥ Icc (0:ℝ) η = Icc c (c+η) := by
    change (fun t : ℝ => c+t) '' Icc 0 η = Icc c (c+η)
    ext v
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    · intro hv
      exact ⟨v-c,⟨by linarith [hv.1],by linarith [hv.2]⟩,by ring⟩
  intro t ht
  have he := iterate_partialV_edge (uniqueDiffOn_Icc (by linarith : c<c+η)) hQ hc n hf
    (c+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  change ((partialV (bncQuadrant c η))^[n] f) (c,c+t) = _ at he
  have htEq := congrFun (iteratedDerivWithin_comp_const_add (n := n)
    (f := fun s => f (c,s)) (s := Icc 0 η) c) t
  rw [himage] at htEq
  exact he.trans htEq.symm

/-- Graph node BNC09-05: the incoming C³ datum
bounds its actual pure third scalar/lapse jet. -/
theorem bnc0905_incoming_third_bound {c η K : ℝ} (hη : 0 < η)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (bncQuadrant c η))
    (htr : ContDiffOn ℝ 3 (fun s => f (c,c+s)) (Icc 0 η))
    (hK : YClass.ckNorm 3 η (fun s => f (c,c+s)) ≤ K) :
    ∀ v ∈ Icc c (c+η),
      |partialV (bncQuadrant c η) (partialV (bncQuadrant c η)
        (partialV (bncQuadrant c η) f)) (c,v)| ≤ K := by
  intro v hv
  have ht : v-c ∈ Icc 0 η := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have he := bnc0905_incoming_trace hη 3 hf (v-c) ht
  have hb := (YClass.abs_le_ckNorm (k := 3) htr (j := 3) (by norm_num) ht).trans hK
  rw [← he] at hb
  simpa only [Function.iterate_succ_apply',Function.iterate_zero,id_eq,add_sub_cancel] using hb

end CriticalCollapse.B05274
