module

public import CriticalCollapse.Proofs.RrChainD.StripSourceUniqueness
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe Rrx294

/-- STRIP2-G source identification (Definition 6.2 and STRIP2-CLOSE
§4.6). Two actual positive-radius solutions on different ambient domains
agree on a covered backward rectangle when their radius and scalar data
agree on its two initial characteristics and their lapse agrees at the
corner. The lapse edge data and a positive radius lower bound are proved
internally. The top outgoing endpoint need not be zero. -/
theorem strip2G_ambientRectangle_sourceUniqueness
    {P Q : Set (ℝ × ℝ)} {uIn t VEnd VTop Λ : ℝ}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hu : uIn < t) (hV : VEnd < VTop)
    (hP : IsDoubleNullSolution 3 Λ P Ω r φ)
    (hQ : IsDoubleNullSolution 3 Λ Q Ω' r' φ')
    (hRP : Icc uIn t ×ˢ Icc VEnd VTop ⊆ P)
    (hRQ : Icc uIn t ×ˢ Icc VEnd VTop ⊆ Q)
    (hrPos : ∀ p ∈ Icc uIn t ×ˢ Icc VEnd VTop, 0 < r p ∧ 0 < r' p)
    (hOut : ∀ V ∈ Icc VEnd VTop, r (t,V) = r' (t,V) ∧ φ (t,V) = φ' (t,V))
    (hIn : ∀ u ∈ Icc uIn t, r (u,VEnd) = r' (u,VEnd) ∧ φ (u,VEnd) = φ' (u,VEnd))
    (hrV : ∀ V ∈ Icc VEnd VTop, 0 < partialV Q r' (t,V))
    (hrU : ∀ u ∈ Icc uIn t, partialU Q r' (u,VEnd) < 0)
    (hΩ : Ω (t,VEnd) = Ω' (t,VEnd)) :
    ∀ p ∈ Icc uIn t ×ˢ Icc VEnd VTop,
      Ω p = Ω' p ∧ r p = r' p ∧ φ p = φ' p := by
  let R := Icc uIn t ×ˢ Icc VEnd VTop
  have outR (V : ℝ) (hV' : V ∈ Icc VEnd VTop) : (t,V) ∈ R :=
    ⟨⟨hu.le,le_rfl⟩,hV'⟩
  have inR (u : ℝ) (hu' : u ∈ Icc uIn t) : (u,VEnd) ∈ R :=
    ⟨hu',⟨le_rfl,hV.le⟩⟩
  have outΩ := strip2G_outgoingLapse_unique hV hP hQ
    (fun V hV' => hRP (outR V hV')) (fun V hV' => hRQ (outR V hV'))
    (fun V hV' => (hOut V hV').1) (fun V hV' => (hOut V hV').2) hrV hΩ
  have inΩ := strip2G_incomingLapse_unique hu hP hQ
    (fun u hu' => hRP (inR u hu')) (fun u hu' => hRQ (inR u hu'))
    (fun u hu' => (hIn u hu').1) (fun u hu' => (hIn u hu').2) hrU hΩ
  have hUnique : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hV)
  have hPC : IsDoubleNullSolution 3 Λ R Ω r φ :=
    Model2.isDoubleNullSolution_mono hP hRP hUnique
  have hQC : IsDoubleNullSolution 3 Λ R Ω' r' φ' :=
    Model2.isDoubleNullSolution_mono hQ hRQ hUnique
  have hCompact : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hNonempty : R.Nonempty := ⟨(t,VEnd),outR _ ⟨le_rfl,hV.le⟩⟩
  obtain ⟨p,hp,hpMin⟩ := hCompact.exists_isMinOn hNonempty hPC.2.2.2.1.continuousOn
  obtain ⟨q,hq,hqMin⟩ := hCompact.exists_isMinOn hNonempty hQC.2.2.2.1.continuousOn
  let r0 := min (r p) (r' q)
  have hr0 : 0 < r0 := lt_min (hrPos p hp).1 (hrPos q hq).2
  have hR0 (x : ℝ × ℝ) (hx : x ∈ R) : r0 ≤ r x :=
    (min_le_left _ _).trans (hpMin hx)
  have hR0' (x : ℝ × ℝ) (hx : x ∈ R) : r0 ≤ r' x :=
    (min_le_right _ _).trans (hqMin hx)
  have hRect : R = uIcc t uIn ×ˢ uIcc VEnd VTop := by
    rw [uIcc_of_ge hu.le,uIcc_of_le hV.le]
  have hEq := Goursat.gt17_uniqueness_doubleNull hr0
    (hRect ▸ hPC) (hRect ▸ hQC)
    (fun x hx => hR0 x (hRect.symm ▸ hx))
    (fun x hx => hR0' x (hRect.symm ▸ hx))
    (fun V hV' => by
      rw [uIcc_of_le hV.le] at hV'
      exact ⟨outΩ V hV',(hOut V hV').1,(hOut V hV').2⟩)
    (fun u hu' => by
      rw [uIcc_of_ge hu.le] at hu'
      exact ⟨inΩ u hu',(hIn u hu').1,(hIn u hu').2⟩)
  exact fun x hx => hEq x (hRect ▸ hx)

end CriticalCollapse.RrChainD
