module

public import CriticalCollapse.Proofs.RrChainD.GOverlapLapse

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe

/-- STRIP2-CLOSE §3.1, Region I on the actual outgoing background cone.
The whole-cone within-domain lapse jets agree with the jets computed
on any nontrivial closed Region I subinterval. The coefficient and
cutoff work for both canonical signs with the same choice. The first
two bounds use the STRIP2-DT weights and the third uses the corresponding
term of the STRIP2J-CLOSE §2.1 weight. -/
theorem strip2G_regionILapseCone (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → ∀ uIn ∈ Ico (-U) 0,
      ∀ {uEnd eps vC VC V0 : ℝ}
        {D : NonCollapsingInteriorData uEnd eps Λ}
        (E : NonCollapsingExteriorData D vC VC V0),
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) D.OmegaSq D.radius D.phi →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) D.OmegaSq D.radius D.phi →
      ∀ {left right : ℝ}, left < right → right < 0 → Icc left right ⊆ Icc VC V0 →
      (∀ V ∈ Icc left right, (uEnd,inverseOutgoingChart n V) ∈ regionI c Λ uIn) →
      (∀ V ∈ Icc left right,
        E.OmegaSq (uEnd,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
          D.OmegaSq (uEnd,inverseOutgoingChart n V)) →
      ∀ V ∈ Icc left right, |V|^((n : ℝ)/(c^2+2)) ≤ K*|uEnd|^((1 : ℝ)/2) →
      let S := Icc VC V0
      let L := fun x => Real.log (E.OmegaSq (uEnd,x))
      |iteratedDerivWithin 1 L S V| ≤ C*|V|^((n : ℝ)-1-(n : ℝ)/(c^2+2)) ∧
      |iteratedDerivWithin 2 L S V| ≤ C*|V|^((n : ℝ)-2-(n : ℝ)/(c^2+2)) ∧
      |iteratedDerivWithin 3 L S V| ≤ C*(|V|^((n : ℝ)-3)*|uEnd|^(-(1 : ℝ)/2)) := by
  let q := (2*(n : ℝ)-1)/(2*(n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by positivity)
  let cp := Real.sqrt q
  have hp : cp^2 = q := Real.sq_sqrt hq.le
  have hm : (-cp)^2 = q := by simpa only [neg_sq] using hp
  obtain ⟨UP,hUP,CP,hCP,HP⟩ := strip2G_regionILapseJets_fixedSign n hn cp Λ hΛ hp
  obtain ⟨UM,hUM,CM,hCM,HM⟩ := strip2G_regionILapseJets_fixedSign n hn (-cp) Λ hΛ hm
  let B := max CP CM
  have hB : 0 < B := hCP.trans_le (le_max_left _ _)
  refine ⟨min UP UM,lt_min hUP hUM,B*K,by positivity,?_⟩
  intro c hc uIn huIn uEnd eps vC VC V0 D E hSol hData left right hlt hr0 hsub
    hmap hdata V hV hwidth S L
  let I := Icc left right
  let T := |uEnd|
  let W := |V|
  have hT : 0 < T := abs_pos.mpr D.ha.ne
  have hW : 0 < W := abs_pos.mpr (hV.2.trans_lt hr0).ne
  have hpath : ContDiffOn ℝ 3 (fun x : ℝ => (uEnd,x)) S := by fun_prop
  have hL : ContDiffOn ℝ 3 L S :=
    (E.solution.2.2.1.comp hpath E.cone).log
      (fun x hx => (E.solution.2.2.2.2.2.1 _ (E.cone x hx)).ne')
  have jet_eq (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j L I V = iteratedDerivWithin j L S V := by
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hlt)
      (uniqueDiffOn_Icc E.hVCV0) (hL.of_le (by exact_mod_cast hj)) hV]
  have hTrace : ∀ x ∈ I, L x = Real.log ((2*(n : ℝ)*|x|^(2*(n : ℝ)-1))*
      D.OmegaSq (uEnd,inverseOutgoingChart n x)) := fun x hx => congrArg Real.log (hdata x hx)
  have raw :
      |iteratedDerivWithin 1 L I V| ≤ B*(W^((n : ℝ)-1)*T^(-(1 : ℝ)/2)) ∧
      |iteratedDerivWithin 2 L I V| ≤ B*(W^((n : ℝ)-2)*T^(-(1 : ℝ)/2)) ∧
      |iteratedDerivWithin 3 L I V| ≤ B*(W^((n : ℝ)-3)*T^(-(1 : ℝ)/2)) := by
    have lift {C : ℝ} (hCB : C ≤ B) {j : ℝ} {x : ℝ}
        (h : |x| ≤ C*(W^((n : ℝ)-j)*T^(-(1 : ℝ)/2))) :
        |x| ≤ B*(W^((n : ℝ)-j)*T^(-(1 : ℝ)/2)) :=
      h.trans (mul_le_mul_of_nonneg_right hCB (by positivity))
    have hs : c = cp ∨ c = -cp := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hp.symm)
    rcases hs with rfl | rfl
    · have H := HP uIn ⟨by linarith [huIn.1,min_le_left UP UM],huIn.2⟩
        D.OmegaSq D.radius D.phi hSol hData uEnd left right L hlt hr0 hmap hTrace V hV
      exact ⟨lift (j := 1) (le_max_left _ _) H.1,
        lift (j := 2) (le_max_left _ _) H.2.1,lift (j := 3) (le_max_left _ _) H.2.2⟩
    · have H := HM uIn ⟨by linarith [huIn.1,min_le_right UP UM],huIn.2⟩
        D.OmegaSq D.radius D.phi hSol hData uEnd left right L hlt hr0 hmap hTrace V hV
      exact ⟨lift (j := 1) (le_max_right _ _) H.1,
        lift (j := 2) (le_max_right _ _) H.2.1,lift (j := 3) (le_max_right _ _) H.2.2⟩
  have weight := strip2G_overlapLapseWeight hT hW hwidth
  rw [← jet_eq 1 (by norm_num),← jet_eq 2 (by norm_num),← jet_eq 3 (by norm_num)]
  refine ⟨?_,?_,?_⟩
  · simpa only [mul_assoc] using raw.1.trans (mul_le_mul_of_nonneg_left (weight 1) hB.le)
  · simpa only [mul_assoc] using raw.2.1.trans (mul_le_mul_of_nonneg_left (weight 2) hB.le)
  · exact raw.2.2.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hB.le hK) (by positivity))

end CriticalCollapse.RrChainD
