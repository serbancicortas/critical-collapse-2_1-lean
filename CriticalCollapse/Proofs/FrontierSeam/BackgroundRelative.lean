module

public import CriticalCollapse.Proofs.MiscBGA.BackgroundWitness
public import CriticalCollapse.Proofs.MiscBGB.BackgroundClosed
public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification
public import CriticalCollapse.Proofs.Ria279.OwnerSeven
public import CriticalCollapse.Proofs.LocexRi184.Preliminary
public import CriticalCollapse.Proofs.LocRi191.A3Root
public import CriticalCollapse.Proofs.Ria279.ScalarFirst
public import CriticalCollapse.Proofs.SmallB151.SelfSimilarOde
public import CriticalCollapse.Proofs.GarfR2.Radius

@[expose] public section

namespace CriticalCollapse.FrontierSeam
open Set B0 B0ChainB B0x287 Model2 Ri211 Elem MiscBGB

/-- Graph node BG-CEPS-B1P: the relative outgoing
log-lapse bound for every standing branch-zero background in its
centre-normalized chart on the entire enlarged Region I strip. -/
theorem bgCepsB1p {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let c := b0c n
      let D := regionK (c^2) ((4:ℝ)^(zC c-1)*|Λ|^(1/c^2)) uIn
      let O := paperLapse n Ω
      let R := fun q => r (toUV n q)
      let F := fun q => φ (toUV n q)
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog c) O R F →
      ∀ p ∈ D, ∃ e : ℝ,
        partialV D (fun q => Real.log (renormLapse D O R q)) p =
          (c^2/|p.2|)*((1-Real.sqrt (|p.2|/|p.1|))/(1+Real.sqrt (|p.2|/|p.1|)))*(1+e) ∧
        |e| ≤ C*|p.1|^(2-c^2*(c^2+1)) := by
  obtain ⟨U₁,hU₁,C,hC,H⟩ :=
    MiscBGA.bgCepsB1p_background_of_inputs n hn (b0c n) Λ hΛ (b0Par_c_sq n hn)
  obtain ⟨U₂,hU₂,_,hU₂source,_,_,e,he,heCap,Hstrip⟩ := bgStrip hn hΛ
  let U := min U₁ U₂
  refine ⟨U,lt_min hU₁ hU₂,C,hC,?_⟩
  intro uIn hu V₀ hV₀ Ω r φ c D O R F hSol hCen
  have hu₁ : uIn ∈ Ico (-U₁) 0 :=
    ⟨(neg_le_neg (min_le_left U₁ U₂)).trans hu.1,hu.2⟩
  have hu₂ : |uIn| ≤ U₂ := by
    rw [abs_of_neg hu.2]
    have h := min_le_right U₁ U₂
    have hIn := hu.1
    change -(min U₁ U₂) ≤ uIn at hIn
    linarith only [hIn,h]
  have hus : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 := by
    refine ⟨?_,hu.2⟩
    have h := hu₂.trans hU₂source
    rw [abs_of_neg hu.2] at h
    linarith only [h]
  obtain ⟨ΩI,rI,φI,hI,hIC,Hrelative⟩ := H uIn hu₁
  obtain ⟨hO,hR,hF,_⟩ := Hstrip uIn hu.2 hu₂ ΩI rI φI (hI 2 le_rfl) hIC
  have hK : 0 < (4:ℝ)^(zC c-1)*|Λ|^(1/c^2) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hSub : D ⊆ b0D uIn := by
    intro p hp
    have hv := hp.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))
    exact ⟨hp.1,hp.2.2.1,hv⟩
  have hBg := Prio12.rr64A_standingBackgroundNegative hn hΛ hus hV₀ hSol hCen
  exact Hrelative O R F
    ⟨fun p hp => (hO hp).trans (hBg p (hSub hp)).1.symm,
     fun p hp => (hR hp).trans (hBg p (hSub hp)).2.1.symm,
     fun p hp => (hF hp).trans (hBg p (hSub hp)).2.2.symm⟩

end CriticalCollapse.FrontierSeam
