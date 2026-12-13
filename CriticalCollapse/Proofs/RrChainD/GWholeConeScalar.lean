module

public import CriticalCollapse.Proofs.RrChainD.GRegionIIScalar
public import CriticalCollapse.Proofs.RrChainD.GSourceConeSplit
public import CriticalCollapse.Proofs.RrChainC.DTRegionIUniform
public import CriticalCollapse.Proofs.RrChainC.ConeMonotonicity

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem GammaCe RiiOwnerB RrChainC Rrx294

/-- STRIP2-CLOSE §3.1. The actual Region I and Region II scalar
bounds give a common coefficient for all three background scalar jets,
on the full negative outgoing cone. Positivity of the radial
Jacobian carries the upper radius bound from the zero endpoint to
the full cone. -/
theorem strip2G_wholeConeScalar (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ epsB > 0, ∃ C ≥ (1 : ℝ), ∀ c : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → ∀ uIn ∈ Ico (-U) 0,
      ∀ eps ∈ Ioc (0 : ℝ) epsB, uIn ≤ uEps eps → ∀ V0 : ℝ, 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps) (epsilonVSeam n c Λ eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.phi (uEps eps,V) = D.phi (Eiib299.chartW n (uEps eps,V))) →
      ∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, let T := |uEps eps|
        let I := Icc (epsilonVSeam n c Λ eps) V0
        let f := fun x => E.phi (uEps eps,x)
        |iteratedDerivWithin 1 f I V| ≤ C*(T^(c^2+1)+|V|^((n : ℝ)-1)*T^(-(1 : ℝ)/2)) ∧
        |iteratedDerivWithin 2 f I V| ≤ C*(T^(2*c^2+2)+|V|^((n : ℝ)-2)*T^(-(1 : ℝ)/2)) ∧
        |iteratedDerivWithin 3 f I V| ≤ C*(T^(3*c^2+3)+|V|^((n : ℝ)-3)*T^(-(1 : ℝ)/2)+
          |V|^((n : ℝ)-2-(n : ℝ)/(c^2+2))*T^(c^2+1)) ∧
        |E.radius (uEps eps,V)| ≤ T := by
  obtain ⟨UI,hUI,CI,hCI,HI⟩ := strip2Dt_regionIJets n hn Λ hΛ
  obtain ⟨UII,hUII,CII,hCII,HII⟩ := strip2G_regionIIScalarCone n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  let U := min UI (min UII UG)
  let epsB := min (1/16 : ℝ) (1/(16*(1+|Real.log (|Λ|)/Real.log 4|)))
  let C := max 1 (max CI CII)
  have hC : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨U,lt_min hUI (lt_min hUII hUG),epsB,lt_min (by norm_num) (by positivity),C,hC,?_⟩
  intro c hc uIn huIn eps heps huInE V0 hV0 D E S hSol hData hCurve hRadius hScalar V hV T I f
  have cut {Z : ℝ} (hZ : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨by linarith only [huIn.1,hZ],huIn.2⟩
  have Hgeo := HG c hc uIn (cut ((min_le_right _ _).trans (min_le_right _ _)))
    D.OmegaSq D.radius D.phi hSol hData hCurve
  obtain ⟨hleft,hmid,hregI,hregII⟩ := strip2G_actualConeSplit hn hc hΛ heps.1
    (heps.2.trans (min_le_left _ _)) (heps.2.trans (min_le_right _ _)) huInE E
  let mid := coordV n (vCurve c Λ (uEps eps))
  let J := Icc (epsilonVSeam n c Λ eps) mid
  let R := fun x => E.radius (uEps eps,x)
  have hchart (x : ℝ) (hx : x < 0) :
      Eiib299.chartW n (uEps eps,x) = (uEps eps,inverseOutgoingChart n x) := by
    simp only [Eiib299.chartW,inverseOutgoingChart,abs_of_neg hx]
  have hRegI := HI c hc uIn (cut (min_le_left _ _)) D.OmegaSq D.radius D.phi
    Hgeo.1 Hgeo.2.1 (uEps eps) _ mid R f hleft hmid hregI
    (fun x hx => by
      have hx0 := hx.2.trans_lt hmid
      simpa only [R,hchart x hx0] using hRadius x ⟨hx.1,hx0.le⟩ hx0)
    (fun x hx => by
      have hx0 := hx.2.trans_lt hmid
      simpa only [f,hchart x hx0] using hScalar x ⟨hx.1,hx0.le⟩ hx0)
  have hRegII := HII c hc uIn (cut ((min_le_right _ _).trans (min_le_left _ _))) E
    hSol hData hCurve hleft.le hmid hV0 hregII
    (fun x hx => hScalar x ⟨hleft.le.trans hx.1,hx.2.le⟩ hx.2)
    (fun x hx => hRadius x ⟨hleft.le.trans hx.1,hx.2.le⟩ hx.2)
  have hc3 : ContDiffOn ℝ 3 (fun x : ℝ => (uEps eps,x)) I := by fun_prop
  have hf : ContDiffOn ℝ 3 f I := E.solution.2.2.2.2.1.comp hc3 E.cone
  have jet_eq (k : ℕ) (hk : k ≤ 3) (hVJ : V ∈ J) :
      iteratedDerivWithin k f J V = iteratedDerivWithin k f I V := by
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_subset (Icc_subset_Icc le_rfl (hmid.le.trans hV0))
      (uniqueDiffOn_Icc hleft) (uniqueDiffOn_Icc E.hVCV0)
      (hf.of_le (by exact_mod_cast hk)) hVJ]
  have hRsize : |R V| ≤ T := by
    have hMono := (tildeVComparability_radiusStrictMono E).monotoneOn
    have hVI : V ∈ I := ⟨hV.1,hV.2.trans hV0⟩
    have h0I : 0 ∈ I := ⟨hleft.le.trans hmid.le,hV0⟩
    have hE0 := hleft.trans hmid
    have hNonneg : 0 ≤ R V := by
      apply tildeVComparability_radiusNonneg E _ V hVI
      rw [hRadius _ ⟨le_rfl,hE0.le⟩ hE0,hchart _ hE0]
      exact (Hgeo.2.1.1 _ (hregI _ ⟨le_rfl,hleft.le⟩)).1
    rw [abs_of_nonneg hNonneg]
    exact (hMono hVI h0I hV.2).trans ((le_abs_self _).trans (hRegII 0 ⟨hmid.le,le_rfl⟩).2.2.2)
  have lift {x b d B : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hBC : B ≤ C)
      (hx : x ≤ B*d) : x ≤ C*(b+d) :=
    hx.trans ((mul_le_mul_of_nonneg_right hBC hd).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hb) hC0))
  by_cases hVmid : V ≤ mid
  · have hVJ : V ∈ J := ⟨hV.1,hVmid⟩
    obtain ⟨_,_,_,b1,b2,b3⟩ := hRegI V hVJ
    rw [jet_eq 1 (by norm_num) hVJ,mul_assoc] at b1
    rw [jet_eq 2 (by norm_num) hVJ,mul_assoc] at b2
    rw [jet_eq 3 (by norm_num) hVJ,mul_assoc] at b3
    have hCI' : CI ≤ C := (le_max_left CI CII).trans (le_max_right _ _)
    refine ⟨lift (by positivity) (by positivity) hCI' b1,
      lift (by positivity) (by positivity) hCI' b2,?_,hRsize⟩
    exact (lift (by positivity) (by positivity) hCI' b3).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC0)
  · obtain ⟨b1,b2,b3,_⟩ := hRegII V ⟨le_of_not_ge hVmid,hV.2⟩
    have hCII' : CII ≤ C := (le_max_right CI CII).trans (le_max_right _ _)
    exact ⟨b1.trans (mul_le_mul_of_nonneg_right hCII' (by positivity)),
      b2.trans (mul_le_mul_of_nonneg_right hCII' (by positivity)),
      b3.trans (mul_le_mul_of_nonneg_right hCII' (by positivity)),hRsize⟩

end CriticalCollapse.RrChainD
