module

public import CriticalCollapse.Proofs.RrChainC.DTRegionIRadius
public import CriticalCollapse.Proofs.RrChainC.DTRegionIScalar

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe Ria279

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.1; source L.1124–1204,
L.1242): all six actual radius/scalar outgoing jets on a Region I
cone segment have one coefficient and one cutoff before all source fields. -/
theorem strip2Dt_regionIJets_fixedSign (n : ℕ) (hn : 4 ≤ n)
    (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ →
      ∀ (u left right : ℝ) (R P : ℝ → ℝ), left < right → right < 0 →
      (∀ V ∈ Icc left right, (u,inverseOutgoingChart n V) ∈ regionI c Λ uIn) →
      (∀ V ∈ Icc left right, R V = r (u,inverseOutgoingChart n V)) →
      (∀ V ∈ Icc left right, P V = φ (u,inverseOutgoingChart n V)) →
      ∀ V ∈ Icc left right,
        |iteratedDerivWithin 1 R (Icc left right) V| ≤ C*|V|^(2*(n : ℝ)-1) ∧
        |iteratedDerivWithin 2 R (Icc left right) V| ≤ C*|V|^(2*(n : ℝ)-2) ∧
        |iteratedDerivWithin 3 R (Icc left right) V| ≤ C*|V|^(2*(n : ℝ)-3) ∧
        |iteratedDerivWithin 1 P (Icc left right) V| ≤ C*|V|^((n : ℝ)-1)*|u|^(-(1 : ℝ)/2) ∧
        |iteratedDerivWithin 2 P (Icc left right) V| ≤ C*|V|^((n : ℝ)-2)*|u|^(-(1 : ℝ)/2) ∧
        |iteratedDerivWithin 3 P (Icc left right) V| ≤ C*|V|^((n : ℝ)-3)*|u|^(-(1 : ℝ)/2) := by
  obtain ⟨UR,hUR,CR,hCR,HR⟩ := strip2Dt_regionIRadius n hn c Λ hΛ hc
  obtain ⟨UP,hUP,CP,hCP,HP⟩ := strip2Dt_regionIScalar n hn c Λ hΛ hc
  refine ⟨min UR UP,lt_min hUR hUP,CR+CP,add_pos hCR hCP,?_⟩
  intro uIn huIn Ω r φ hs hd u left right R P hlr hr0 hmap hR hP V hV
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith only [huIn.1,min_le_left UR UP],huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith only [huIn.1,min_le_right UR UP],huIn.2⟩
  obtain ⟨r1,r2,r3⟩ := HR uIn huR Ω r φ hs hd u left right R hlr hmap hR V hV (hV.2.trans_lt hr0)
  obtain ⟨p1,p2,p3⟩ := HP uIn huP Ω r φ hs hd u left right P hlr hr0 hmap hP V hV
  have liftR {x Y : ℝ} (hY : 0 ≤ Y) (hx : |x| ≤ CR*Y) : |x| ≤ (CR+CP)*Y :=
    hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCP.le) hY)
  have liftP {x Y : ℝ} (hY : 0 ≤ Y) (hx : |x| ≤ CP*Y) : |x| ≤ (CR+CP)*Y :=
    hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCR.le) hY)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using liftR (by positivity) r1
  · simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using liftR (by positivity) r2
  · simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using liftR (by positivity) r3
  · simpa only [mul_assoc] using liftP (by positivity)
      (show |iteratedDerivWithin 1 P (Icc left right) V| ≤ CP*(|V|^((n : ℝ)-1)*|u|^(-(1 : ℝ)/2)) by simpa only [mul_assoc] using p1)
  · simpa only [mul_assoc] using liftP (by positivity)
      (show |iteratedDerivWithin 2 P (Icc left right) V| ≤ CP*(|V|^((n : ℝ)-2)*|u|^(-(1 : ℝ)/2)) by simpa only [mul_assoc] using p2)
  · simpa only [mul_assoc] using liftP (by positivity)
      (show |iteratedDerivWithin 3 P (Icc left right) V| ≤ CP*(|V|^((n : ℝ)-3)*|u|^(-(1 : ℝ)/2)) by simpa only [mul_assoc] using p3)

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.1; source L.1124–1204,
L.1242): a common coefficient/cutoff for all six actual Region I cone
jets, chosen before both canonical signs, epsilon and all solution fields.
The conclusions are stated directly; no result bundle is introduced. -/
theorem strip2Dt_regionIJets (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ →
      ∀ (u left right : ℝ) (R P : ℝ → ℝ), left < right → right < 0 →
      (∀ V ∈ Icc left right, (u,inverseOutgoingChart n V) ∈ regionI c Λ uIn) →
      (∀ V ∈ Icc left right, R V = r (u,inverseOutgoingChart n V)) →
      (∀ V ∈ Icc left right, P V = φ (u,inverseOutgoingChart n V)) →
      ∀ V ∈ Icc left right,
        |iteratedDerivWithin 1 R (Icc left right) V| ≤ C*|V|^(2*(n : ℝ)-1) ∧
        |iteratedDerivWithin 2 R (Icc left right) V| ≤ C*|V|^(2*(n : ℝ)-2) ∧
        |iteratedDerivWithin 3 R (Icc left right) V| ≤ C*|V|^(2*(n : ℝ)-3) ∧
        |iteratedDerivWithin 1 P (Icc left right) V| ≤ C*|V|^((n : ℝ)-1)*|u|^(-(1 : ℝ)/2) ∧
        |iteratedDerivWithin 2 P (Icc left right) V| ≤ C*|V|^((n : ℝ)-2)*|u|^(-(1 : ℝ)/2) ∧
        |iteratedDerivWithin 3 P (Icc left right) V| ≤ C*|V|^((n : ℝ)-3)*|u|^(-(1 : ℝ)/2) := by
  let q : ℝ := (2*(n : ℝ)-1)/(2*(n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by positivity)
  let c0 := Real.sqrt q
  have hc0 : c0^2 = q := Real.sq_sqrt hq.le
  have hcN : (-c0)^2 = q := by simpa only [neg_sq] using hc0
  obtain ⟨UP,hUP,CP,hCP,HP⟩ := strip2Dt_regionIJets_fixedSign n hn c0 Λ hΛ hc0
  obtain ⟨UN,hUN,CN,hCN,HN⟩ := strip2Dt_regionIJets_fixedSign n hn (-c0) Λ hΛ hcN
  refine ⟨min UP UN,lt_min hUP hUN,CP+CN,add_pos hCP hCN,?_⟩
  intro c hc uIn huIn Ω r φ hs hd u left right R P hlr hr0 hmap hR hP V hV
  have signs : c = c0 ∨ c = -c0 := by
    have hcp : 0 < c0 := Real.sqrt_pos.mpr hq
    rcases le_or_gt 0 c with h | h
    · left; nlinarith only [hc,hc0,h,hcp]
    · right; nlinarith only [hc,hc0,h,hcp]
  have lift {A : ℝ} (hAC : A ≤ CP+CN)
      (h :
        |iteratedDerivWithin 1 R (Icc left right) V| ≤ A*|V|^(2*(n : ℝ)-1) ∧
        |iteratedDerivWithin 2 R (Icc left right) V| ≤ A*|V|^(2*(n : ℝ)-2) ∧
        |iteratedDerivWithin 3 R (Icc left right) V| ≤ A*|V|^(2*(n : ℝ)-3) ∧
        |iteratedDerivWithin 1 P (Icc left right) V| ≤ A*|V|^((n : ℝ)-1)*|u|^(-(1 : ℝ)/2) ∧
        |iteratedDerivWithin 2 P (Icc left right) V| ≤ A*|V|^((n : ℝ)-2)*|u|^(-(1 : ℝ)/2) ∧
        |iteratedDerivWithin 3 P (Icc left right) V| ≤ A*|V|^((n : ℝ)-3)*|u|^(-(1 : ℝ)/2)) :
        |iteratedDerivWithin 1 R (Icc left right) V| ≤ (CP+CN)*|V|^(2*(n : ℝ)-1) ∧
        |iteratedDerivWithin 2 R (Icc left right) V| ≤ (CP+CN)*|V|^(2*(n : ℝ)-2) ∧
        |iteratedDerivWithin 3 R (Icc left right) V| ≤ (CP+CN)*|V|^(2*(n : ℝ)-3) ∧
        |iteratedDerivWithin 1 P (Icc left right) V| ≤ (CP+CN)*|V|^((n : ℝ)-1)*|u|^(-(1 : ℝ)/2) ∧
        |iteratedDerivWithin 2 P (Icc left right) V| ≤ (CP+CN)*|V|^((n : ℝ)-2)*|u|^(-(1 : ℝ)/2) ∧
        |iteratedDerivWithin 3 P (Icc left right) V| ≤ (CP+CN)*|V|^((n : ℝ)-3)*|u|^(-(1 : ℝ)/2) := by
    obtain ⟨r1,r2,r3,p1,p2,p3⟩ := h
    refine And.intro (r1.trans (by gcongr)) (And.intro (r2.trans (by gcongr))
      (And.intro (r3.trans (by gcongr)) (And.intro (p1.trans (by gcongr))
      (And.intro (p2.trans (by gcongr)) (p3.trans (by gcongr))))))
  rcases signs with rfl | rfl
  · exact lift (le_add_of_nonneg_right hCN.le)
      (HP uIn ⟨by linarith only [huIn.1,min_le_left UP UN],huIn.2⟩ Ω r φ hs hd u left right R P hlr hr0 hmap hR hP V hV)
  · exact lift (le_add_of_nonneg_left hCP.le)
      (HN uIn ⟨by linarith only [huIn.1,min_le_right UP UN],huIn.2⟩ Ω r φ hs hd u left right R P hlr hr0 hmap hR hP V hV)

end CriticalCollapse.RrChainC
