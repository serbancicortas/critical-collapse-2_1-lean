module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.ClosedBootstrap
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SharpRadius
public import CriticalCollapse.Proofs.CondIIF_PHI.Main
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.EnergyChartReadings
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.MatchingData
import CriticalCollapse.Proofs.RrChainE.FirstStripPhysicalBootstrapEnergy
import CriticalCollapse.Proofs.MiscBGB.PhysicalSolution
import CriticalCollapse.Proofs.FrontierSEG3.Main

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom O2Chain NCData MiscBGB RiiEps EpsChainB

/-- The sharp radius and scalar rows, and the logarithmic comparisons, on the prescribed lower solution. -/
theorem regionIIEpsilonPart2_prescribedSharpDifferences :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀,
    let θ := η / (40*(n:ℝ))
    ∃ C₀ > 0, ∃ C > 0, ∃ U > 0, ∃ E > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let I := NCData.regionIEps uIn (uEps ε) c Λ ε
      let De := I ∪ S
      ∀ Ωe re φe : ℝ × ℝ → ℝ, uIn < uEps ε → De ⊆ D → IsDoubleNullSolution 3 Λ De Ωe re φe →
        HasCenterData De (phiCenterLog d) Ωe re φe → HasCenterData I (phiCenterLog d) Ωe re φe →
        (∀ v, (uEps ε,v) ∈ I → re (uEps ε,v) = r (uEps ε,v) ∧
          φe (uEps ε,v) = (1-ε)*φb (toUV n (uEps ε,v))) →
      let γ := Model2.renormLapse D Ω r
      let γe := Model2.renormLapse De Ωe re
      let dv := chartVPartial n (c^2) D r
      let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d^2) De re

      let T := EpsChainB.firstStripV n c Λ uIn ε
      let inv := fun z : ℝ × ℝ => (z.1,b0vOfV n z.2)
      let R := re ∘ inv
      let Φ := φe ∘ inv
      let scaled := fun z => (1-ε)*φb z
      (∀ p ∈ S, 0 < partialV De re p) →
      (∀ p ∈ S,
        |Real.log (γe p / γ p)| ≤ (2*C₀)*ε*(1+Real.log (1/|p.1|)) ∧
        |Real.log (dve p)-Real.log (dv p)| ≤ (2*C₀)*ε*(1+Real.log (1/|p.1|))) ∧
      ∀ z ∈ T,
        let x := |z.1|
        |R z - rb z| ≤ C*θ⁻¹*ε*x^(c^2+2-θ) ∧
        |differenceU T R rb z| ≤ C*θ⁻¹*ε*x^(2-θ) ∧
        |differenceV T n ε (partialU T R) (partialU T rb) z| ≤ C*θ⁻¹*ε*x^(c^2+1-θ) ∧
        |differenceU T Φ scaled z| ≤ C*θ⁻¹^2*ε*x^((c^2-1)/2-2*θ) ∧
        |differenceV T n ε Φ scaled z| ≤ C*θ⁻¹^2*ε*
          (x^(c^2+1-2*θ)+(1+Real.log (1/|z.2|))*|z.2|^((n:ℝ)-1)*x^(-(1/2):ℝ)) := by
  intro n hn Λ hΛ c α
  obtain ⟨ηB,hηB,hcap,Boot⟩ := firstStrip_prescribedClosedBootstrap n hn Λ hΛ
  obtain ⟨ηR,hηR,_,Rad⟩ := firstStrip_prescribedSharpRadius n hn Λ hΛ
  obtain ⟨ηF,hηF,_,Phi⟩ := IIF_PHI_of_skel FrontierSEG3.iifR FrontierSEG3.o2Boot n hn Λ hΛ
  let η₀ := min ηB (min ηR (min ηF 1))
  refine ⟨η₀,lt_min hηB (lt_min hηR (lt_min hηF one_pos)),(min_le_left _ _).trans hcap,?_⟩
  intro η hη θ
  have eta {j : ℝ} (hj : η₀ ≤ j) : η ∈ Ioc 0 j := ⟨hη.1,hη.2.trans hj⟩
  obtain ⟨C₀,hC₀,Cb,hCb,_,_,UB,hUB,EB,hEB,_,boot⟩ := Boot η (eta (min_le_left _ _))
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
  refine ⟨C₀,hC₀,max Cr Cf,hCr.trans_le (le_max_left _ _),U,lt_min hUB (lt_min hUR
    (lt_min hUA (lt_min hUM hUF))),E,lt_min hEB (lt_min hER (lt_min hEA (lt_min hEM hEF))),?_⟩
  intro uIn hu V₀ hV Ob rb fb hs hc ε he d S D O r I De Oe re fe hut hDB hse hce hci htr
    γ γe dv dve T inv R Φ scaled hpos
  have cone {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have cut {Z : ℝ} (h : E ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have H := boot uIn (cone (min_le_left _ _)) V₀ hV Ob rb fb hs hc ε (cut (min_le_left _ _))
    Oe re fe hut hDB hse hce hci htr hpos
  have logs := fun p hp => (H p hp).2.2
  have hr := rad uIn (cone (by simp [U,min_le_iff])) V₀ hV Ob rb fb hs hc ε
    (cut (by simp [E,min_le_iff])) De Oe re fe subset_union_right subset_union_left hse hce htr hpos logs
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
    (fun z hz => ⟨(hr z hz).1,(hr z hz).2.1⟩)
    (by rintro _ ⟨p,hp,rfl⟩; exact (H p hp).1)
  refine ⟨logs,?_⟩
  intro z hz
  have grow {L a w : ℝ} (hL : 0 < L) (hle : L ≤ max Cr Cf) (h : |a| ≤ L*w) :=
    h.trans (mul_le_mul_of_nonneg_right hle (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) hL))
  obtain ⟨r₀,r₁,r₂,_⟩ := hr z hz
  obtain ⟨f₀,f₁,_⟩ := hphi z hz
  simp only [mul_assoc] at r₀ r₁ r₂ f₀ f₁ ⊢
  exact ⟨grow hCr (le_max_left _ _) r₀,grow hCr (le_max_left _ _) r₁,grow hCr (le_max_left _ _) r₂,
    grow hCf (le_max_right _ _) f₀,grow hCf (le_max_right _ _) f₁⟩

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_prescribedSharpDifferences
