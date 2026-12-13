module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.IncomingFromExterior

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull B0

/-- The exterior C¹ comparisons and the first two paired radial scalar
comparisons imply both frozen incoming conclusions. The constants and cutoff
precede the perturbation, its terminal time, its carrier and its fields. -/
theorem exteriorIncoming_from_frozenComparisons {n : ℕ} (hn : 1 ≤ n)
    {c Λ a V₀ W C α loss : ℝ} (ha : a < 0) (ha1 : -1 ≤ a)
    (hL : coordV n (vCurve c Λ a) < 0) (hW : 0 < W) (hWV : W < V₀)
    (hC : 0 < C) (hloss : loss ≤ 2) (hGap : 0 < 2-α-loss)
    {Ω r φ : ℝ × ℝ → ℝ} :
    let D := regionIIV n c Λ a ∪ regionExt a V₀
    IsDoubleNullSolution 3 Λ D Ω r φ → (∀ p ∈ D, 0 < partialV D r p) →
    ∃ δ > 0, ∃ C_in > 0, ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ b ∈ Ico a 0,
    ∀ (PT : Set (ℝ × ℝ)) (rT φT : ℝ × ℝ → ℝ),
    let Q := Icc a b ×ˢ Icc (0 : ℝ) W
    Q ⊆ PT → DifferentiableOn ℝ rT PT → DifferentiableOn ℝ φT PT →
    rT (b,0) = r (b,0) → φT (b,0) = (1-ε)*φ (b,0) →
    (∀ p ∈ Q,
      |rT p-r p| ≤ C*(ε*|p.1|^(c^2+2-loss)) ∧
      |partialU PT rT p-partialU D r p| ≤ C*(ε*(|p.1|^(2-loss)+p.2*|p.1|^(c^2+1-loss))) ∧
      |partialU PT φT p-(1-ε)*partialU D φ p| ≤ C*(ε*|p.1|^(1-α-loss)) ∧
      |partialV PT φT p-(1-ε)*partialV D φ p| ≤ C*(ε*|p.1|^(c^2+1-loss)) ∧
      |bondiDr1 PT rT φT p-(1-ε)*bondiDr1 D r φ p| ≤ C*(ε*|p.1|^(-1-loss)) ∧
      |bondiDr2 PT rT φT p-(1-ε)*bondiDr2 D r φ p| ≤ C*(ε*|p.1|^(-2-loss))) →
    (∀ w ∈ Icc 0 W, ∃ v, (a,v) ∈ D ∧ rT (a,w) = r (a,v)) ∧
    ∀ w v, w ∈ Icc 0 W → (a,v) ∈ D → rT (a,w) = r (a,v) →
      |φT (a,w)-φ (a,v)| ≤ C_in*ε ∧
      |bondiDr1 PT rT φT (a,w)-bondiDr1 D r φ (a,v)| ≤ C_in*ε ∧
      |bondiDr2 PT rT φT (a,w)-bondiDr2 D r φ (a,v)| ≤ C_in*ε := by
  intro D hSol hPos
  let CD := 2*C
  let CV := C*|a|^(c^2+1-loss)
  let S := CD/(2-α-loss)+CV*W
  let J₁ := C*|a|^(-1-loss)
  let J₂ := C*|a|^(-2-loss)
  let CJ := max S (max J₁ J₂)
  have hCD : 0 < CD := by dsimp [CD]; positivity
  have hCV : 0 < CV := mul_pos hC (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _)
  have hS : 0 ≤ S := add_nonneg (div_nonneg hCD.le hGap.le) (mul_nonneg hCV.le hW.le)
  obtain ⟨δ,hδ,Cin,hCin,hin⟩ := exteriorIncoming_equalRadius_fromExterior hn ha hL hW hWV
    (mul_pos hC (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) (c^2+2-loss)))
    (hS.trans (le_max_left _ _) : 0 ≤ CJ) hSol hPos
  refine ⟨δ,hδ,Cin,hCin,?_⟩
  intro ε hε b hb PT rT φT Q hSub hrT hφT hrb hφb hRows
  have hD : Q ⊆ D := fun p hp => Or.inr ⟨hp.1.1,hp.1.2.trans_lt hb.2,hp.2.1,hp.2.2.trans hWV.le⟩
  have hA : a ∈ Icc a b := ⟨le_rfl,hb.1⟩
  have h0 : (0 : ℝ) ∈ Icc 0 W := ⟨le_rfl,hW.le⟩
  have hedge (u : ℝ) (hu : u ∈ Icc a b) := hRows (u,0) ⟨hu,h0⟩
  have hc (w : ℝ) (hw : w ∈ Icc 0 W) := hRows (a,w) ⟨hA,hw⟩
  have hScalar := exteriorIncoming_pairedScalar (η := loss) (α := α) (CD := CD) (CV := CV)
    hb.1 hb.2 ha1 hW hε.1.le hCD.le hCV.le hloss hGap hrT
    (hSol.2.2.2.1.differentiableOn (by decide)) hφT
    (hSol.2.2.2.2.1.differentiableOn (by decide)) hSub hD hrb hφb
    (fun u hu => by
      refine ⟨?_,?_⟩
      · unfold Gt36.bondiGammabar
        rw [← mul_sub,abs_mul,show |(-2 : ℝ)| = 2 by norm_num]
        have h := (hedge u hu).2.1
        simp only [zero_mul,add_zero] at h
        calc
          _ ≤ 2*(C*(ε*|u|^(2-loss))) := mul_le_mul_of_nonneg_left h (by norm_num)
          _ = _ := by dsimp [CD]; ring
      · have h := (hedge u hu).2.2.1
        change _ ≤ C*(ε*|u|^(1-α-loss)) at h
        calc
          _ ≤ C*(ε*|u|^(1-α-loss)) := h
          _ = C*ε*|u|^(1-α-loss) := by ring
          _ ≤ CD*ε*|u|^(1-α-loss) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp [CD]; linarith : C ≤ CD) hε.1.le) (by positivity))
    (fun w hw => by simpa only [CV,mul_left_comm,mul_comm,mul_assoc] using (hc w hw).2.2.2.1)
  apply hin ε hε PT rT φT
  · intro w hw
    simpa only [mul_comm,mul_left_comm,mul_assoc] using (hc w hw).1
  intro w hw j hj
  interval_cases j
  · exact (hScalar w hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le)
  · change |bondiDr1 PT rT φT (a,w)-(1-ε)*bondiDr1 D r φ (a,w)| ≤ CJ*ε
    have h : |bondiDr1 PT rT φT (a,w)-(1-ε)*bondiDr1 D r φ (a,w)| ≤ J₁*ε := by simpa only [J₁,mul_comm,mul_left_comm,mul_assoc] using (hc w hw).2.2.2.2.1
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε.1.le)
  · change |bondiDr2 PT rT φT (a,w)-(1-ε)*bondiDr2 D r φ (a,w)| ≤ CJ*ε
    have h : |bondiDr2 PT rT φT (a,w)-(1-ε)*bondiDr2 D r φ (a,w)| ≤ J₂*ε := by simpa only [J₂,mul_comm,mul_left_comm,mul_assoc] using (hc w hw).2.2.2.2.2
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hε.1.le)

end CriticalCollapse.Cond
