module

public import CriticalCollapse.Proofs.P66ExtA.ExteriorAttainedCoverage
public import CriticalCollapse.Proofs.DoubleNull.GT32

@[expose] public section
namespace CriticalCollapse.P66ExtA

open Set Geom LocRi191 DoubleNull C3xCont212
set_option autoImplicit false

/-- Outgoing coordinate pullback of a domain (GT-32, GENERAL-THEORY L.884–904). -/
def outgoingChartDomain (I J : Set ℝ) (χ : ℝ → ℝ) (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (I ×ˢ J) ∩ (fun p : ℝ × ℝ => (p.1,χ p.2)) ⁻¹' D

/-- Outgoing coordinate pullback of a scalar (GT-32, GENERAL-THEORY L.884–904). -/
def outgoingChartField (χ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  f (p.1,χ p.2)

/-- Squared lapse pullback with the outgoing within-domain Jacobian
(GT-32, GENERAL-THEORY L.884–904). -/
noncomputable def outgoingChartLapse (J : Set ℝ) (χ : ℝ → ℝ) (Ω : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := Ω (p.1,χ p.2)*derivWithin χ J p.2

/-- P66-APP and EXT-RECT (P66-CLOSE §6, EXTE-CLOSE §2). The full native
exterior rectangle extends the maximal mixed development once its incoming
trace is attained. An outgoing C4 chart change on the exterior suffices.
Pasting occurs in the mixed development's own chart, preserving the centre
and its data. The full native exterior belongs to the resulting domain. -/
theorem exteriorMaximalCoverage_through_outgoingChart
    {a b W Λ : ℝ} (hab : a < b) (hW : 0 < W) (hΛ : Λ < 0)
    {χ χi : ℝ → ℝ}
    (hχ : IsIncrDiffeoOn 4 χ χi (Icc 0 W) (Icc (χ 0) (χ W)))
    (hb : b < χ 0)
    {c : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b (χ W)) (dataM a b (χ W)) centerLine c Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d)
    (hSeam : (a,χ 0) ∈ d.domain)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hSolution : IsDoubleNullSolution 3 Λ (kR a b 0 W) Ω r φ)
    (hPositive : ∀ p ∈ kR a b 0 W, 0 < r p)
    (hAttained : ∀ p ∈ dataR a b 0 W,
      Ω p = outgoingChartLapse (Icc 0 W) χ d.lapse p ∧
      r p = outgoingChartField χ d.radius p ∧ φ p = outgoingChartField χ d.scalar p) :
    d.domain = kM a b (χ W) ∧
    outgoingChartDomain (Icc a b) (Icc 0 W) χ d.domain = kR a b 0 W ∧
    ∀ p ∈ kR a b 0 W,
      Ω p = outgoingChartLapse (Icc 0 W) χ d.lapse p ∧
      r p = outgoingChartField χ d.radius p ∧ φ p = outgoingChartField χ d.scalar p := by
  let I := Icc a b
  let J := Icc (0 : ℝ) W
  let J' := Icc (χ 0) (χ W)
  let Q := kR a b 0 W
  let Q' := kR a b (χ 0) (χ W)
  let Ω' := outgoingChartLapse J' χi Ω
  let r' := outgoingChartField χi r
  let φ' := outgoingChartField χi φ
  have h0 : (0 : ℝ) ∈ J := ⟨le_rfl,hW.le⟩
  have htop : W ∈ J := ⟨hW.le,le_rfl⟩
  have hWidth : χ 0 < χ W := hχ.strictMonoOn h0 htop hW
  have hId : IsIncrDiffeoOn 4 (id : ℝ → ℝ) id I I :=
    ⟨ordConnected_Icc,ordConnected_Icc,
      ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩,
      fun _ h => h,fun _ h => h,fun _ _ => rfl,fun _ _ => rfl,
      contDiffOn_id,contDiffOn_id,fun _ _ _ _ h => h⟩
  have hChart : IsNullReparam 4 id id χi χ I I J' J Q' Q := by
    refine ⟨hId,hχ.symm,Subset.rfl,?_⟩
    ext p
    constructor
    · intro hp
      exact ⟨(p.1,χ p.2),⟨hp.1,hχ.mapsTo hp.2⟩,Prod.ext rfl (hχ.leftInvOn hp.2)⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨hp.1,hχ.mapsTo_inv hp.2⟩
  have hS : IsDoubleNullSolution 3 Λ Q' Ω' r' φ' := by
    apply (isDoubleNullSolution_reparam_iff (k := 3) hChart
      (fun _ _ => rfl) (fun _ _ => rfl) ?_).mp hSolution
    intro p hp
    have hid := (hasDerivWithinAt_id p.1 I).derivWithin (uniqueDiffOn_Icc hab p.1 hp.1)
    change Ω (p.1,χi p.2) =
      (Ω (p.1,χi p.2)*derivWithin χi J' p.2)/(derivWithin id I p.1*derivWithin χi J' p.2)
    rw [hid,one_mul,mul_div_cancel_right₀ _ (hχ.symm.derivWithin_pos (by norm_num) hp.2).ne']
  have hPos' : ∀ p ∈ Q', 0 < r' p := fun p hp =>
    hPositive (p.1,χi p.2) ⟨hp.1,hχ.mapsTo_inv hp.2⟩
  have hRound (p : ℝ × ℝ) (hp : p ∈ Q) :
      derivWithin χ J p.2 * Ω' (p.1,χ p.2) = Ω p ∧
      r' (p.1,χ p.2) = r p ∧ φ' (p.1,χ p.2) = φ p := by
    have hi := hχ.leftInvOn hp.2
    have hDer := hχ.derivWithin_inv_mul (by norm_num) hp.2
    change derivWithin χi J' (χ p.2) * derivWithin χ J p.2 = 1 at hDer
    refine ⟨?_,?_,?_⟩
    · change derivWithin χ J p.2 * (Ω (p.1,χi (χ p.2)) * derivWithin χi J' (χ p.2)) = Ω p
      calc
        _ = Ω p * (derivWithin χi J' (χ p.2) * derivWithin χ J p.2) := by rw [hi]; ring
        _ = Ω p := by rw [hDer,mul_one]
    · change r (p.1,χi (χ p.2)) = r p
      rw [hi]
    · change φ (p.1,χi (χ p.2)) = φ p
      rw [hi]
  have hTransfer (p : ℝ × ℝ) (hp : p ∈ Q) (hpd : p ∈ dataR a b 0 W) :
      Ω' (p.1,χ p.2) = d.lapse (p.1,χ p.2) ∧
      r' (p.1,χ p.2) = d.radius (p.1,χ p.2) ∧
      φ' (p.1,χ p.2) = d.scalar (p.1,χ p.2) := by
    obtain ⟨hO,hr,hφ⟩ := hRound p hp
    obtain ⟨hOd,hrd,hφd⟩ := hAttained p hpd
    have hOd' : Ω p = derivWithin χ J p.2 * d.lapse (p.1,χ p.2) := by
      rw [mul_comm]
      exact hOd
    have hDer := hχ.derivWithin_pos (by norm_num) hp.2
    exact ⟨(mul_left_cancel₀ hDer.ne' (hO.trans hOd')),hr.trans hrd,hφ.trans hφd⟩
  have hOut : ∀ v ∈ J', Ω' (b,v) = Ωd (b,v) ∧ r' (b,v) = rd (b,v) ∧
      φ' (b,v) = φd (b,v) := by
    intro v hv
    have hV := hχ.mapsTo_inv hv
    have h := hTransfer (b,χi v) ⟨⟨hab.le,le_rfl⟩,hV⟩ (Or.inl ⟨rfl,hV⟩)
    have hp : (b,v) ∈ dataM a b (χ W) := Or.inr ⟨rfl,hb.le.trans hv.1,hv.2⟩
    simpa only [hχ.rightInvOn hv,d.data.1 hp,d.data.2.1 hp,d.data.2.2 hp] using h
  have hIn : ∀ u ∈ I, d.lapse (u,χ 0) = Ω' (u,χ 0) ∧
      d.radius (u,χ 0) = r' (u,χ 0) ∧ d.scalar (u,χ 0) = φ' (u,χ 0) := by
    intro u hu
    have h := hTransfer (u,0) ⟨hu,h0⟩ (Or.inr ⟨hu,rfl⟩)
    exact ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
  let lo := (b + χ 0)/2
  have hbLo : b < lo := by dsimp [lo]; linarith
  have hlo : lo < χ 0 := by dsimp [lo]; linarith
  have hStrip : I ×ˢ Icc lo (χ 0) ⊆ d.domain := by
    intro p hp
    exact d.past.2 (a,χ 0) hSeam p
      ⟨hp.1.1,hp.1.2,hp.1.2.trans (hbLo.le.trans hp.2.1),hp.2.2.trans hWidth.le⟩
      ⟨hp.1.1,hp.2.2⟩
  have hStripPos (p : ℝ × ℝ) (hp : p ∈ I ×ˢ Icc lo (χ 0)) : 0 < d.radius p :=
    d.positive p (hStrip hp) (ne_of_lt (hp.1.2.trans_lt (hbLo.trans_le hp.2.1)))
  have hEdge (v : ℝ) (hv : v ∈ Icc lo (χ W)) : (b,v) ∈ dataM a b (χ W) :=
    Or.inr ⟨rfl,hbLo.le.trans hv.1,hv.2⟩
  have hSlice : MapsTo (fun v : ℝ => (b,v)) (Icc lo (χ W)) d.domain :=
    fun v hv => d.contains (hEdge v hv)
  have hΩ : ContDiffOn ℝ 3 (fun v => Ωd (b,v)) (Icc lo (χ W)) :=
    (d.solution.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hSlice).congr
      (fun v hv => (d.data.1 (hEdge v hv)).symm)
  have hL : ContDiffOn ℝ 3 (fun v => Real.log (Ωd (b,v))) (Icc lo (χ W)) :=
    hΩ.log (fun v hv => ((d.data.1 (hEdge v hv)) ▸
      d.solution.2.2.2.2.2.1 _ (hSlice hv)).ne')
  have hR : ContDiffOn ℝ 4 (fun v => rd (b,v)) (Icc lo (χ W)) :=
    (d.solution.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hSlice).congr
      (fun v hv => (d.data.2.1 (hEdge v hv)).symm)
  have hP : ContDiffOn ℝ 3 (fun v => φd (b,v)) (Icc lo (χ W)) :=
    (d.solution.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hSlice).congr
      (fun v hv => (d.data.2.2 (hEdge v hv)).symm)
  obtain ⟨hD,hSub,hΩ,hr,hφ,_⟩ := exteriorMaximalCoverage_of_attainedData hab hb hWidth hΛ d hmax
    hlo hStrip hS hPos' hOut hStripPos hIn hL hR hP
  have hMap (p : ℝ × ℝ) (hp : p ∈ Q) : (p.1,χ p.2) ∈ Q' := ⟨hp.1,hχ.mapsTo hp.2⟩
  refine ⟨hD,Subset.antisymm (fun _ hp => hp.1) (fun p hp => ⟨hp,hSub (hMap p hp)⟩),?_⟩
  intro p hp
  obtain ⟨hO,hRp,hPp⟩ := hRound p hp
  have hs := hMap p hp
  refine ⟨?_,hRp.symm.trans (hr hs).symm,hPp.symm.trans (hφ hs).symm⟩
  change Ω p = d.lapse (p.1,χ p.2) * derivWithin χ J p.2
  rw [mul_comm,hΩ hs]
  exact hO.symm


/-- P66-APP and EXT-RECT (P66-BOOTSTRAP §0.3, EXTE-CLOSE §2).
Use the native rectangle with its prescribed outgoing datum and the actual
ingoing trace of the mixed development. The two developments' attainment
clauses identify all three fields, including the corner, before pasting in
the mixed chart. -/
theorem exteriorMaximalCoverage_from_nativeRectangle
    {a b W Λ : ℝ} (hab : a < b) (hW : 0 < W) (hΛ : Λ < 0)
    {χ χi : ℝ → ℝ}
    (hχ : IsIncrDiffeoOn 4 χ χi (Icc 0 W) (Icc (χ 0) (χ W))) (hb : b < χ 0)
    {c : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b (χ W)) (dataM a b (χ W)) centerLine c Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d) (hSeam : (a,χ 0) ∈ d.domain)
    {X : ℝ → ℝ × ℝ × ℝ}
    (hX : ∀ w ∈ Icc 0 W,
      X w = (outgoingChartField χ rd (b,w),Real.log (outgoingChartLapse (Icc 0 W) χ Ωd (b,w)),
        outgoingChartField χ φd (b,w))) :
    let inTrace := fun u =>
      (outgoingChartField χ d.radius (u,0),Real.log (outgoingChartLapse (Icc 0 W) χ d.lapse (u,0)),
        outgoingChartField χ d.scalar (u,0))
    let data := rectangleDatum b inTrace X
    ∀ e : BackwardDevelopment 2 Λ (kR a b 0 W) (dataR a b 0 W) ∅ (fun _ => 0)
        (fun p => Real.exp (data p).2.1) (fun p => (data p).1) (fun p => (data p).2.2),
      e.domain = kR a b 0 W →
      IsDoubleNullSolution 3 Λ (kR a b 0 W) e.lapse e.radius e.scalar →
      d.domain = kM a b (χ W) ∧
      outgoingChartDomain (Icc a b) (Icc 0 W) χ d.domain = kR a b 0 W ∧
      ∀ p ∈ kR a b 0 W,
        e.lapse p = outgoingChartLapse (Icc 0 W) χ d.lapse p ∧
        e.radius p = outgoingChartField χ d.radius p ∧ e.scalar p = outgoingChartField χ d.scalar p := by
  intro inTrace data e he hSolution
  refine exteriorMaximalCoverage_through_outgoingChart hab hW hΛ hχ hb d hmax hSeam
    hSolution (fun p hp => e.positive p (he.symm ▸ hp) (by simp)) ?_
  have h0 : (0 : ℝ) ∈ Icc 0 W := ⟨le_rfl,hW.le⟩
  have hW' : W ∈ Icc 0 W := ⟨hW.le,le_rfl⟩
  have hWidth := hχ.strictMonoOn h0 hW' hW
  intro p hp
  by_cases hpb : p.1 = b
  · have hpv : p.2 ∈ Icc 0 W := hp.elim And.right (fun h => h.2.symm ▸ h0)
    have hχpv := hχ.mapsTo hpv
    have hd : (b,χ p.2) ∈ dataM a b (χ W) := Or.inr ⟨rfl,hb.le.trans hχpv.1,hχpv.2⟩
    have hL : 0 < outgoingChartLapse (Icc 0 W) χ Ωd (b,p.2) := by
      change 0 < Ωd (b,χ p.2)*derivWithin χ (Icc 0 W) p.2
      rw [← d.data.1 hd]
      exact mul_pos (d.solution.2.2.2.2.2.1 _ (d.contains hd)) (hχ.derivWithin_pos (by norm_num) hpv)
    have hL' : 0 < Ωd (b,χ p.2)*derivWithin χ (Icc 0 W) p.2 := hL
    have hData := hX _ hpv
    have hE := And.intro (e.data.1 hp) (And.intro (e.data.2.1 hp) (e.data.2.2 hp))
    simpa only [data,rectangleDatum,hpb,ite_true,hData,Real.exp_log hL',outgoingChartLapse,
      outgoingChartField,d.data.1 hd,d.data.2.1 hd,d.data.2.2 hd] using hE
  · have hin : p ∈ Icc a b ×ˢ ({0} : Set ℝ) := hp.elim (fun h => False.elim (hpb h.1))
        (fun h => ⟨h.1,mem_singleton_iff.mpr h.2⟩)
    obtain ⟨hu,hv⟩ := hin
    have hv' : p.2 = 0 := mem_singleton_iff.mp hv
    have hd : (p.1,χ 0) ∈ d.domain := d.past.2 (a,χ 0) hSeam _
      ⟨hu.1,hu.2,hu.2.trans hb.le,hWidth.le⟩ ⟨hu.1,le_rfl⟩
    have hL : 0 < outgoingChartLapse (Icc 0 W) χ d.lapse (p.1,0) :=
      mul_pos (d.solution.2.2.2.2.2.1 _ hd) (hχ.derivWithin_pos (by norm_num) h0)
    rcases p with ⟨u,v⟩
    change v = 0 at hv'
    subst v
    have hE := And.intro (e.data.1 hp) (And.intro (e.data.2.1 hp) (e.data.2.2 hp))
    simpa only [data,rectangleDatum,hpb,ite_false,inTrace,Real.exp_log hL] using hE

end CriticalCollapse.P66ExtA
