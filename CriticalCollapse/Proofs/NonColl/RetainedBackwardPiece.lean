module

public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.Ri211.BndPos
public import CriticalCollapse.Proofs.Bnc181.RpLoc
public import CriticalCollapse.Proofs.Gt36Q.Gluing
public import CriticalCollapse.Proofs.J0c.Calculus

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Geom LocRi191 Gt36Q.Gluing

/-- BN-11(ii) and BN-12 (BRANCH-NEGATIVE L.348–378). On the compact
retained backward region, restriction of the same development supplies
the classical solution, regular centre, and positive expansion on both
cones. The expansion comes from the prescribed outgoing radius and the
backward radius equation, including where the incoming segment starts
at the diagonal. -/
theorem bn11_retainedBackwardPiece
    {Λ a t X b : ℝ} {centreDatum : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine
      centreDatum Ωd rd φd)
    (hΛ : Λ ≤ 0) (hat : a < t) (htb : t < b) (hbX : b ≤ X)
    (hcovered : kM a t b ⊆ d.domain)
    (hCone : ∀ v ∈ Icc t X, 0 < derivWithin (fun s => rd (t,s)) (Icc t X) v) :
    let K := kM a t b
    IsDoubleNullSolution 3 Λ K d.lapse d.radius d.scalar ∧
    GluingRegularCentre Λ K d.lapse d.radius ∧
    (∀ p ∈ K, 0 < partialV K d.radius p) ∧
    (∀ v ∈ Icc t b, d.radius (t,v) = rd (t,v) ∧ d.scalar (t,v) = φd (t,v)) := by
  let K := kM a t b
  have hK := gtContU_uniqueDiff_kM hat htb
  have hS := Model2.isDoubleNullSolution_mono d.solution hcovered hK
  have hDiff := d.solution.2.2.2.1.differentiableOn (by norm_num)
  have hDiffK := hS.2.2.2.1.differentiableOn (by norm_num)
  have hDiag (s : ℝ) (hs : (s,s) ∈ K) :=
    d.centre (s,s) ⟨hcovered hs,rfl⟩
  have hMass (s : ℝ) (hs : (s,s) ∈ K) : hawkingMass Λ K d.lapse d.radius (s,s) = 0 := by
    have hDs : s ∈ Icc a t := ⟨hs.1,hs.2.1⟩
    have hmap (x : ℝ) (hx : x ∈ Icc a t) : (x,x) ∈ K :=
      ⟨hx.1,hx.2,le_rfl,hx.2.trans htb.le⟩
    have hDiagDer := J0c.hasDerivWithinAt_diagonal (hDiffK _ hs) hmap
    have hZero : HasDerivWithinAt (fun x => d.radius (x,x)) 0 (Icc a t) s :=
      (hasDerivWithinAt_const s (Icc a t) (0 : ℝ)).congr
        (fun x hx => (hDiag x (hmap x hx)).1) (hDiag s hs).1
    have hSum : partialU K d.radius (s,s) + partialV K d.radius (s,s) = 0 :=
      (uniqueDiffOn_Icc hat s hDs).eq_deriv _ hDiagDer hZero
    have hv : partialV K d.radius (s,s) = 1/2 :=
      (Model2.partialV_subset hcovered hK hs (hDiff _ (hcovered hs))).trans (hDiag s hs).2.1
    have hu : partialU K d.radius (s,s) = -1/2 := by linarith
    norm_num [hawkingMass,(hDiag s hs).1,(hDiag s hs).2.2.1,hu,hv]
  have hCentre : GluingRegularCentre Λ K d.lapse d.radius :=
    ⟨fun s hs => (hDiag s hs).1,
      fun p hp hlt => d.positive p (hcovered hp) hlt.ne,hMass⟩
  have hLine : MapsTo (fun v => (t,v)) (Icc t X) d.domain :=
    fun v hv => d.contains (Or.inr ⟨rfl,hv⟩)
  have hTrace : EqOn (fun v => d.radius (t,v)) (fun v => rd (t,v)) (Icc t X) :=
    fun v hv => d.data.2.1 (show (t,v) ∈ dataM a t X from Or.inr ⟨rfl,hv⟩)
  have hTop (v : ℝ) (hv : v ∈ Icc t X) : 0 < partialV d.domain d.radius (t,v) := by
    have hDer := Bnc181.hasDerivWithinAt_slice_v (hDiff _ (hLine hv)) hLine
    rw [← hDer.derivWithin (uniqueDiffOn_Icc (htb.trans_le hbX) v hv),
      derivWithin_congr hTrace (hTrace hv)]
    exact hCone v hv
  refine ⟨hS,hCentre,?_,?_⟩
  · intro p hp
    rw [Model2.partialV_subset hcovered hK hp (hDiff _ (hcovered hp))]
    let w := min t p.2
    have hpw : p.1 ≤ w := le_min hp.2.1 hp.2.2.1
    have hSeg (x : ℝ) (hx : x ∈ Icc p.1 w) : (x,p.2) ∈ K :=
      ⟨hp.1.trans hx.1,hx.2.trans (min_le_left _ _),
        hx.2.trans (min_le_right _ _),hp.2.2.2⟩
    have hr (x : ℝ) (hx : x ∈ Icc p.1 w) : 0 ≤ d.radius (x,p.2) := by
      rcases (hSeg x hx).2.2.1.lt_or_eq with hlt | he
      · exact (hCentre.radiusPositive _ (hSeg x hx) hlt).le
      · change x = p.2 at he
        subst x
        exact (hCentre.radiusZero _ (hSeg _ hx)).ge
    have hw : 0 < partialV d.domain d.radius (w,p.2) := by
      rcases le_total t p.2 with h | h
      · rw [show w = t from min_eq_left h]
        exact hTop p.2 ⟨h,hp.2.2.2.trans hbX⟩
      · have hW : w = p.2 := min_eq_right h
        rw [hW,(hDiag _ (hW ▸ hSeg w ⟨hpw,le_rfl⟩)).2.1]
        norm_num
    exact hw.trans_le (Ri211.bndPos_segment d.solution hΛ hpw (fun x hx => hcovered (hSeg x hx)) hr)
  · intro v hv
    have ht : (t,v) ∈ dataM a t X := Or.inr ⟨rfl,hv.1,hv.2.trans hbX⟩
    exact ⟨d.data.2.1 ht,d.data.2.2 ht⟩

end CriticalCollapse.NonColl
