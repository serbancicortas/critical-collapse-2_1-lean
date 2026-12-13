module

public import CriticalCollapse.Proofs.RiiEps.RadialChart
public import CriticalCollapse.Proofs.BnChainD.InverseConvergence
public import CriticalCollapse.Proofs.BnChainD.Composition

@[expose] public section

namespace CriticalCollapse.BnChainE

open Set Filter Topology

/-- Graph node BNC-07/route-direct, closed radial chart
: positive slope and the source
endpoint coverage construct the actual classical inverse on the
common radial interval. Its regularity is derived from the landed
one-sided inverse theorem, rather than assumed as a proof input. -/
theorem bnc07_common_segment_chart {a b H : ℝ} (hab : a < b)
    {r : ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin r (Icc a b) x)
    (hleft : r a=0) (hright : H ≤ r b) :
    ContDiffOn ℝ 2 (Function.invFunOn r (Icc a b)) (Icc 0 H) ∧
      MapsTo (Function.invFunOn r (Icc a b)) (Icc 0 H) (Icc a b) ∧
      (∀ ρ ∈ Icc 0 H, r (Function.invFunOn r (Icc a b) ρ)=ρ) := by
  obtain ⟨_,_,hi,_,_⟩ := RiiEps.radial_compact_chart hab hr hr hpos
  have hmono : StrictMonoOn r (Icc a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hr.continuousOn
      (fun x hx => ((hr.differentiableOn (by norm_num) x
        (interior_subset hx)).hasDerivWithinAt).mono interior_subset)
      (fun x hx => hpos x (interior_subset hx))
  have him : r '' Icc a b = Icc (r a) (r b) :=
    hr.continuousOn.image_Icc_of_monotoneOn hab.le hmono.monotoneOn
  have hsub : Icc (0 : ℝ) H ⊆ r '' Icc a b := by
    rw [him,hleft]
    exact fun _ h => ⟨h.1,h.2.trans hright⟩
  have hsub' : Icc (0 : ℝ) H ⊆ Icc (r a) (r b) := by
    simpa only [him] using hsub
  exact ⟨(hi.of_le (by norm_num)).mono hsub',
    (surjOn_image r (Icc a b)).mapsTo_invFunOn.mono hsub Subset.rfl,
    fun ρ hρ => (surjOn_image r (Icc a b)).rightInvOn_invFunOn (hsub hρ)⟩

/-- Graph node BNC-07/route-direct, inverse-and-composition
argument: once BNC-06 supplies
the source C² convergence on the common segment, the actual
set-theoretic radial inverses converge in C² and the induced scalar
data converge in the exact C² norm. All inverse and composition
identities are proved, including within-interval endpoint jets.
Construction of that common segment from the full moving-domain
predecessor is a separate source instantiation. -/
theorem bnc07_routeDirect_common_segment
    {a b H c : ℝ} (hab : a < b) (hH : 0 < H) (hc : 0 < c)
    {rn fn : ℕ → ℝ → ℝ} {r f : ℝ → ℝ}
    (hrn : ∀ n, ContDiffOn ℝ 3 (rn n) (Icc a b))
    (hr : ContDiffOn ℝ 3 r (Icc a b))
    (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (Icc a b))
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hlown : ∀ n, ∀ x ∈ Icc a b, c ≤ derivWithin (rn n) (Icc a b) x)
    (hlow : ∀ x ∈ Icc a b, c ≤ derivWithin r (Icc a b) x)
    (hleftn : ∀ n, rn n a=0) (hleft : r a=0)
    (hrightn : ∀ n, H ≤ rn n b) (hright : H ≤ r b)
    (hR : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (rn n) (Icc a b))
      (iteratedDerivWithin j r (Icc a b)) atTop (Icc a b))
    (hF : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fn n) (Icc a b))
      (iteratedDerivWithin j f (Icc a b)) atTop (Icc a b)) :
    Tendsto (fun n => YClass.ckNorm 2 H
      ((fn n ∘ Function.invFunOn (rn n) (Icc a b))-
        (f ∘ Function.invFunOn r (Icc a b)))) atTop (𝓝 0) := by
  have hchartn (n : ℕ) := bnc07_common_segment_chart hab (hrn n)
    (fun x hx => hc.trans_le (hlown n x hx)) (hleftn n) (hrightn n)
  have hchart := bnc07_common_segment_chart hab hr
    (fun x hx => hc.trans_le (hlow x hx)) hleft hright
  have hinverse := BnChainD.bnc07_inverse_c2 hab hH hc
    (fun n => (hrn n).of_le (by norm_num)) (hr.of_le (by norm_num))
    (fun n => (hchartn n).1) hchart.1
    (fun n => (hchartn n).2.1) hchart.2.1
    (fun n => (hchartn n).2.2) hchart.2.2 hlown hlow hR
  have hcomp := BnChainD.bnc07_composition_c2 hab hH hfn hf
    (fun n => (hchartn n).1) hchart.1
    (fun n => (hchartn n).2.1) hchart.2.1 hF hinverse
  exact BnChainD.bnc07_ckNorm_of_uniform_jets hH
    (fun n => (hfn n).comp (hchartn n).1 (hchartn n).2.1)
    (hf.comp hchart.1 hchart.2.1) hcomp

end CriticalCollapse.BnChainE
