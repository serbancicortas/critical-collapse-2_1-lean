module

public import CriticalCollapse.Proofs.RrChainD.OutgoingTraceUniqueness
public import CriticalCollapse.Proofs.RrChainD.IncomingTraceUniqueness
public import CriticalCollapse.Proofs.Goursat.GT17

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe Rrx294

/-- STRIP2-G source identification (Definition 6.2 and STRIP2-CLOSE
§4.6). Two positive-radius C3 strip solutions with the prescribed common
radius and scalar data on both characteristics, the physical derivative
signs, and one lapse corner normalization agree on the entire closed
strip. The lapse edge identities and the radius lower bound required by
the landed GT-17 theorem are derived inside the proof. -/
theorem strip2G_closedStrip_sourceUniqueness {uIn t VEnd Λ : ℝ}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hu : uIn < t) (hV : VEnd < 0)
    (hP : IsDoubleNullSolution 3 Λ (strip2 uIn t VEnd) Ω r φ)
    (hQ : IsDoubleNullSolution 3 Λ (strip2 uIn t VEnd) Ω' r' φ')
    (hrPos : ∀ p ∈ strip2 uIn t VEnd, 0 < r p ∧ 0 < r' p)
    (hOut : ∀ V ∈ Icc VEnd 0, r (t,V) = r' (t,V) ∧ φ (t,V) = φ' (t,V))
    (hIn : ∀ u ∈ Icc uIn t, r (u,VEnd) = r' (u,VEnd) ∧ φ (u,VEnd) = φ' (u,VEnd))
    (hrV : ∀ V ∈ Icc VEnd 0, 0 < partialV (strip2 uIn t VEnd) r' (t,V))
    (hrU : ∀ u ∈ Icc uIn t, partialU (strip2 uIn t VEnd) r' (u,VEnd) < 0)
    (hΩ : Ω (t,VEnd) = Ω' (t,VEnd)) :
    ∀ p ∈ strip2 uIn t VEnd, Ω p = Ω' p ∧ r p = r' p ∧ φ p = φ' p := by
  have outCone (V : ℝ) (hV' : V ∈ Icc VEnd 0) : (t,V) ∈ strip2 uIn t VEnd :=
    ⟨hu.le,le_rfl,hV'⟩
  have inCone (u : ℝ) (hu' : u ∈ Icc uIn t) : (u,VEnd) ∈ strip2 uIn t VEnd :=
    ⟨hu'.1,hu'.2,le_rfl,hV.le⟩
  have outΩ := strip2G_outgoingLapse_unique hV hP hQ outCone outCone
    (fun V hV' => (hOut V hV').1) (fun V hV' => (hOut V hV').2) hrV hΩ
  have inΩ := strip2G_incomingLapse_unique hu hP hQ inCone inCone
    (fun u hu' => (hIn u hu').1) (fun u hu' => (hIn u hu').2) hrU hΩ
  have hStrip : strip2 uIn t VEnd = uIcc t uIn ×ˢ uIcc VEnd 0 := by
    rw [uIcc_of_ge hu.le,uIcc_of_le hV.le]
    ext p
    simp only [strip2,mem_ofPred_eq,mem_prod,mem_Icc]
    tauto
  have hCompact : IsCompact (strip2 uIn t VEnd) := by
    rw [hStrip,uIcc_of_ge hu.le,uIcc_of_le hV.le]
    exact isCompact_Icc.prod isCompact_Icc
  have hNonempty : (strip2 uIn t VEnd).Nonempty := ⟨(t,VEnd),outCone _ ⟨le_rfl,hV.le⟩⟩
  obtain ⟨p,hp,hpMin⟩ := hCompact.exists_isMinOn hNonempty hP.2.2.2.1.continuousOn
  obtain ⟨q,hq,hqMin⟩ := hCompact.exists_isMinOn hNonempty hQ.2.2.2.1.continuousOn
  let r0 := min (r p) (r' q)
  have hr0 : 0 < r0 := lt_min (hrPos p hp).1 (hrPos q hq).2
  have hR (x : ℝ × ℝ) (hx : x ∈ strip2 uIn t VEnd) : r0 ≤ r x :=
    (min_le_left _ _).trans (hpMin hx)
  have hR' (x : ℝ × ℝ) (hx : x ∈ strip2 uIn t VEnd) : r0 ≤ r' x :=
    (min_le_right _ _).trans (hqMin hx)
  have hUnique := Goursat.gt17_uniqueness_doubleNull hr0
    (hStrip ▸ hP) (hStrip ▸ hQ)
    (fun x hx => hR x (hStrip.symm ▸ hx)) (fun x hx => hR' x (hStrip.symm ▸ hx))
    (fun V hV' => by
      rw [uIcc_of_le hV.le] at hV'
      exact ⟨outΩ V hV',(hOut V hV').1,(hOut V hV').2⟩)
    (fun u hu' => by
      rw [uIcc_of_ge hu.le] at hu'
      exact ⟨inΩ u hu',(hIn u hu').1,(hIn u hu').2⟩)
  exact fun x hx => hUnique x (hStrip ▸ hx)

end CriticalCollapse.RrChainD
