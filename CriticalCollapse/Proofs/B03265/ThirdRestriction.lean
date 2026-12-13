module

public import CriticalCollapse.Proofs.B03265.ThirdTrace
public import CriticalCollapse.Proofs.GtCore148.GT19
public import CriticalCollapse.Proofs.GtMisc.Continuation

@[expose] public section
namespace CriticalCollapse.B03265
open Set YClass Gt18L2 Core239 Rho260

/-- Graph node C3-CT-MAIN/route-banach, final restriction
: restriction to a positive initial
subinterval preserves both exact sum-norm radii of B³. -/
theorem thirdTraceBall_restrict {β a b K K3 c : ℝ} {F : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hF : F ∈ thirdTraceBall β b K K3 c) :
    F ∈ thirdTraceBall β a K K3 c := by
  have hlow := traceBall_restrict ha hab hF.1
  have h3 := hF.2.1.mono (Icc_subset_Icc le_rfl hab)
  have hsub := holderSet_iter_restrict (β := β) ha hab hF.2.1 (le_refl 3)
  have hB := hF.2.2.1.mono hsub
  have hck : ckNorm 3 a F ≤ ckNorm 3 b F := by
    apply ckNorm_le ckNorm_nonneg
    intro j hj x hx
    rw [iteratedDerivWithin_restrict ha hab hF.2.1 hj hx]
    exact abs_le_ckNorm hF.2.1 hj ⟨hx.1,hx.2.trans hab⟩
  have hH : holderSemi β a (iteratedDerivWithin 3 F (Icc 0 a)) ≤
      holderSemi β b (iteratedDerivWithin 3 F (Icc 0 b)) := by
    apply Real.sSup_le
    · intro q hq
      exact le_csSup hF.2.2.1 (hsub hq)
    · exact Inv216.norm_two_nonneg_holder
  exact ⟨hlow,h3,hB,(add_le_add hck hH).trans hF.2.2.2⟩

/-- Graph node C3-CT-MAIN/route-banach, agreement on the common
triangle: any two model
developments of the same datum agree on their common triangle,
also when their classical orders or outer lengths differ. -/
theorem c3CtMain_commonTriangle {k l : ℕ} {Λ V W : ℝ} {f : ℝ → ℝ}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ (V/2) f (CentreExt.centreTriangle 0 V) Ω r φ)
    (h' : IsDevelopment l Λ (W/2) f (CentreExt.centreTriangle 0 W) Ω' r' φ') :
    EqOn (GtMisc.fieldTuple Ω r φ) (GtMisc.fieldTuple Ω' r' φ')
      (CentreExt.centreTriangle 0 (min V W)) := by
  intro p hp
  have hpV : p ∈ CentreExt.centreTriangle 0 V :=
    ⟨hp.1,hp.2.1,hp.2.2.trans (min_le_left _ _)⟩
  have hpW : p ∈ CentreExt.centreTriangle 0 W :=
    ⟨hp.1,hp.2.1,hp.2.2.trans (min_le_right _ _)⟩
  exact GtCore148.gt19_domainOfDependence h h' (R := min V W/2)
    (fun _ _ => rfl) ⟨⟨hpV,hpW⟩,by
      calc
        p.2 ≤ min V W := hp.2.2
        _ = 2 * (min V W / 2) := by ring⟩

end CriticalCollapse.B03265
