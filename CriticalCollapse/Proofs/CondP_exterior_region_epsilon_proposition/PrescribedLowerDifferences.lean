module

public import CriticalCollapse.Proofs.CondIIF_PHI.Main
import CriticalCollapse.Proofs.FrontierSEG3.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BackgroundCoefficients
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.MatchingData

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom O2Chain NCData MiscBGB RiiEps EpsChainB

/-- The incoming derivative comparisons on the prescribed first strip.
The energy bound is used at loss `2 * θ` in the closed bootstrap interface
to give the loss `4 * θ` required by the scalar comparison. -/
theorem exteriorFirstStrip_prescribedLowerDifferences :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀,
    let θ := η / (40*(n:ℝ))
    ∃ C > 0, ∃ U > 0, ∃ E > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let D := b0D uIn
      let r := rb ∘ toUV n
      let I := NCData.regionIEps uIn (uEps ε) c Λ ε
      let De := I ∪ S
      ∀ Ωe re φe : ℝ × ℝ → ℝ, De ⊆ D → IsDoubleNullSolution 3 Λ De Ωe re φe →
        HasCenterData De (phiCenterLog d) Ωe re φe → HasCenterData I (phiCenterLog d) Ωe re φe →
        (∀ v, (uEps ε,v) ∈ I → re (uEps ε,v) = r (uEps ε,v) ∧
          φe (uEps ε,v) = (1-ε)*φb (toUV n (uEps ε,v))) →
      let T := EpsChainB.firstStripV n c Λ uIn ε
      let inv := fun z : ℝ × ℝ => (z.1,b0vOfV n z.2)
      let R := re ∘ inv
      let Φ := φe ∘ inv
      let scaled := fun z => (1-ε)*φb z
      (∀ p ∈ S, 0 < partialV De re p) →
      ∀ z ∈ T,
        let x := |z.1|
        |differenceU T R rb z| ≤ C*θ⁻¹*ε*x^(2-θ) ∧
        |differenceU T Φ scaled z| ≤ C*θ⁻¹^2*ε*x^((c^2-1)/2-2*θ) := by
  intro n hn Λ hΛ c α
  obtain ⟨ηB,hηB,hcap,Boot⟩ := FrontierSEG3.o2Boot n hn Λ hΛ
  obtain ⟨ηR,hηR,_,Rad⟩ := FrontierSEG3.iifR n hn Λ hΛ
  obtain ⟨ηF,hηF,_,Phi⟩ := IIF_PHI_of_skel FrontierSEG3.iifR FrontierSEG3.o2Boot n hn Λ hΛ
  let η₀ := min ηB (min ηR (min ηF 1))
  refine ⟨η₀,lt_min hηB (lt_min hηR (lt_min hηF one_pos)),(min_le_left _ _).trans hcap,?_⟩
  intro η hη θ
  have eta {j : ℝ} (hj : η₀ ≤ j) : η ∈ Ioc 0 j := ⟨hη.1,hη.2.trans hj⟩
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 < θ := div_pos hη.1 (by positivity)
  have hθη : 2*θ ≤ η := by
    dsimp only [θ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg hη.1.le (show 0 ≤ 40*(n:ℝ)-2 by linarith)]
  obtain ⟨C₀,hC₀,Cb,hCb,_,_,UB,hUB,EB,hEB,_,boot⟩ :=
    Boot (2*θ) ⟨by positivity,hθη.trans (eta (min_le_left _ _)).2⟩
  obtain ⟨Cr,hCr,UR,hUR,ER,hER,_,rad⟩ := Rad η (eta (by simp [η₀,min_le_iff])) C₀ hC₀
  obtain ⟨A,hA,UA,hUA,EA,hEA,back⟩ := firstStrip_c1BackgroundCoefficients hn hΛ
  obtain ⟨M,hM,UM,hUM,EM,hEM,matchRows⟩ := firstStrip_c1MatchingAndAnchor hn hΛ (eta (by simp [η₀,min_le_iff]))
  let B := max A M
  have hAB : A ≤ B := le_max_left _ _
  have hMB : M ≤ B := le_max_right _ _
  obtain ⟨Cf,hCf,UF,hUF,EF,hEF,_,scalar⟩ := Phi η (eta (by simp [η₀,min_le_iff]))
    B (hA.trans_le hAB) C₀ hC₀ Cb hCb Cr hCr
  let U := min UB (min UR (min UA (min UM UF)))
  let E := min EB (min ER (min EA (min EM EF)))
  refine ⟨max Cr Cf,hCr.trans_le (le_max_left _ _),U,lt_min hUB (lt_min hUR
    (lt_min hUA (lt_min hUM hUF))),E,lt_min hEB (lt_min hER (lt_min hEA (lt_min hEM hEF))),?_⟩
  intro uIn hu V₀ hV Ob rb fb hs hc ε he d S D r I De Oe re fe _ hse hce hci htr
    T inv R Φ scaled hpos
  have cone {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have cut {Z : ℝ} (h : E ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have H := boot uIn (cone (min_le_left _ _)) V₀ hV Ob rb fb hs hc ε (cut (min_le_left _ _))
    De Oe re fe subset_union_right subset_union_left hse hci htr
  have logs := fun p hp => (H p hp).2.2
  have hr := rad uIn (cone (by simp [U,min_le_iff])) V₀ hV Ob rb fb hs hc ε
    (cut (by simp [E,min_le_iff])) De Oe re fe subset_union_right subset_union_left hse hci htr logs
  have hb := back uIn (cone (by simp [U,min_le_iff])) V₀ hV Ob rb fb hs hc ε
    ⟨he.1,he.2.trans_le ((min_le_left _ _).trans (by simp [E,min_le_iff]))⟩
  have hm := (matchRows uIn (cone (by simp [U,min_le_iff])) V₀ hV Ob rb fb hs hc ε
    (cut (by simp [E,min_le_iff])) De Oe re fe subset_union_left hse hce htr).1
  have hphi := scalar uIn (cone (by simp [U,min_le_iff])) V₀ hV Ob rb fb hs hc ε
    (cut (by simp [E,min_le_iff])) De Oe re fe subset_union_right (LocRi191.gtContU_solution_two hse)
    (fun p hp => by
      obtain ⟨_,hv,hl,hh,hu',_,hdv,hprod,hγ,hfu,hfv⟩ := hb p hp
      exact ⟨hv,hpos p hp,hl,hh,hu',hprod.trans (by gcongr),hdv.trans (by gcongr),
        hγ.trans (by gcongr),hfu.trans (by gcongr),hfv.trans (by gcongr)⟩)
    logs (fun u hu' => by
      obtain ⟨_,_,h₃,h₄,h₅⟩ := hm u hu'
      have grow {z w : ℝ} (hz : |z| ≤ M*w) : |z| ≤ B*w := hz.trans
        (mul_le_mul_of_nonneg_right hMB (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hz) hM))
      exact ⟨by simpa only [mul_assoc] using grow (by simpa only [mul_assoc] using h₃),by simpa only [mul_assoc] using grow (by simpa only [mul_assoc] using h₄),
        by simpa only [mul_assoc] using grow (by simpa only [mul_assoc] using h₅)⟩)
    (fun z hz => ⟨(hr z hz).1,(hr z hz).2.2.1⟩)
    (by
      rintro _ ⟨p,hp,rfl⟩
      have h := (H p hp).1
      change _ ≤ 8*Cb*ε^2*|p.1|^(α+c^2-1-2*(2*θ)) at h
      change _ ≤ 8*Cb*ε^2*|p.1|^(α+c^2-1-4*θ)
      rw [show 2*(2*θ) = 4*θ by ring] at h
      exact h)
  intro z hz
  have grow {L a w : ℝ} (hL : 0 < L) (hle : L ≤ max Cr Cf) (h : |a| ≤ L*w) :=
    h.trans (mul_le_mul_of_nonneg_right hle (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) hL))
  have hrU := (hr z hz).2.2.1
  have hφU := (hphi z hz).1
  simp only [mul_assoc] at hrU hφU ⊢
  exact ⟨grow hCr (le_max_left _ _) hrU,grow hCf (le_max_right _ _) hφU⟩

end CriticalCollapse.Cond
