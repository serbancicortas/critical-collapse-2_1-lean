module

public import CriticalCollapse.Proofs.H4Glue.ExteriorEndpoint
public import CriticalCollapse.Proofs.H4Glue.ExteriorTraceWeights
public import CriticalCollapse.Proofs.H4Glue.ExteriorSecondWeights

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory B0.Hyp51

/-- Graph node H4-EXT (H4-CHECK L237–240): integrate the genuine
second transport jet back from u=0 using only the derived exterior rows.
The vanishing endpoint trace, source integrability and FTC identity are
all proved here from C3 scalar/C4 radius and the landed H4 transport.
The coefficient and weight are uniform in the outgoing slice. -/
theorem h4Ext_physical_endpoint_of_inputs {Q : Rectangle} {Λ uin b w C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (huin : uin < 0) (hb : 0 < b) (hI : Q.I = Ico uin 0) (hJ : Q.J = Icc 0 b)
    (hw : 1 ≤ w) (hC : 2 ≤ C)
    (hB0IN51 : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ p ∈ Q.domain, 0 < r p)
    (hrad : ∀ p ∈ Q.domain, |p.1|/4 ≤ r p)
    (hrupper : ∀ p ∈ Q.domain, r p ≤ C*|p.1|)
    (hr1 : ∀ p ∈ Q.domain, |v Q 1 r p| ≤ C*|p.1|^(w+1))
    (hr2 : ∀ p ∈ Q.domain, |v Q 2 r p| ≤ C*|p.1|^(2*w+1))
    (hr3 : ∀ p ∈ Q.domain, |v Q 3 r p| ≤ C*|p.1|^(3*w+1))
    (hpu : ∀ p ∈ Q.domain, |partialU Q.domain φ p| ≤ C*|p.1|^(-1:ℝ))
    (hpuv : ∀ p ∈ Q.domain, |v Q 1 (partialU Q.domain φ) p| ≤ C*|p.1|^(w-1))
    (hpuvv : ∀ p ∈ Q.domain, |v Q 2 (partialU Q.domain φ) p| ≤ C*|p.1|^(2*w-1))
    (hpv : ∀ p ∈ Q.domain, |v Q 1 φ p| ≤ C*|p.1|^w)
    (hpvv : ∀ p ∈ Q.domain, |v Q 2 φ p| ≤ C*|p.1|^(2*w))
    (hpvvv : ∀ p ∈ Q.domain, |v Q 3 φ p| ≤ C*|p.1|^(3*w)) :
    ∀ u ∈ Ico uin 0, ∀ V ∈ Icc 0 b,
      v Q 2 (fun p => Real.sqrt (r p)*partialV Q.domain φ p) (u,V) =
        ∫ t in u..0, v Q 2
          (fun p => partialV Q.domain r p*partialU Q.domain φ p/(2*Real.sqrt (r p))) (t,V) := by
  let F := fun p => Real.sqrt (r p)*partialV Q.domain φ p
  let S := fun p => partialV Q.domain r p*partialU Q.domain φ p/(2*Real.sqrt (r p))
  have hF : ContDiffOn ℝ 2 F Q.domain :=
    (((hB0IN51.2.2.2.1.of_le (by norm_num)).sqrt (fun p hp => (hr p hp).ne')).mul
      (Calc.contDiffOn_partialV Q.unique hB0IN51.2.2.2.2.1))
  have hGc : ContinuousOn (v Q 2 F) Q.domain := (v_regular Q 2 0 hF).continuousOn
  have hqc : ContinuousOn (v Q 2 S) Q.domain :=
    (h4Ext_source_third_continuous hB0IN51 hr).1.continuousOn
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  intro u hu V hV
  have hmap : MapsTo (fun t => (t,V)) (Ico u 0) Q.domain := by
    intro t ht
    exact ⟨hI.symm ▸ ⟨hu.1.trans ht.1,ht.2⟩,hJ.symm ▸ hV⟩
  have hGbound : ∀ t ∈ Ico u 0,
      |v Q 2 F (t,V)| ≤ (4*(2*C^8)^2)*|t|^(3*w+1/2) := by
    intro t ht
    exact h4Ext_second_transport_bound_of_inputs hb hJ hB0IN51 hr (hmap ht)
      (abs_pos.mpr ht.2.ne) hC (hrad _ (hmap ht)) (hrupper _ (hmap ht))
      (hr1 _ (hmap ht)) (hr2 _ (hmap ht)) (hr3 _ (hmap ht))
      (hpv _ (hmap ht)) (hpvv _ (hmap ht)) (hpvvv _ (hmap ht))
  have hqbound : ∀ t ∈ Ico u 0,
      |v Q 2 S (t,V)| ≤ (10*C^9)*|t|^(3*w-1/2) := by
    intro t ht
    exact h4Ext_source_second_bound_of_inputs hB0IN51 hr (hmap ht)
      (abs_pos.mpr ht.2.ne) hC (hrad _ (hmap ht)) (hr1 _ (hmap ht))
      (hr2 _ (hmap ht)) (hr3 _ (hmap ht)) (hpu _ (hmap ht))
      (hpuv _ (hmap ht)) (hpuvv _ (hmap ht))
  apply h4Ext_integral_from_endpoint hu.2 (by linarith only [hw] : -1 < 3*w-1/2)
    (by linarith only [hw] : 0 < 3*w+1/2) (by positivity)
    (hGc.comp (continuous_id.prodMk continuous_const).continuousOn hmap)
    (hqc.comp (continuous_id.prodMk continuous_const).continuousOn hmap) ?_ hGbound hqbound
  intro t ht
  have hd := Trans.h4Trans_commuted_slice Q.ordI Q.nontrivialI Q.ordJ Q.nontrivialJ
    hB0IN51 (by norm_num : 1 ≤ 2) (by norm_num : 2+1 ≤ 3) hr (hmap ht)
  exact hd.mono (fun x hx => hI.symm ▸ ⟨hu.1.trans hx.1,hx.2⟩)

end CriticalCollapse.H4Glue
