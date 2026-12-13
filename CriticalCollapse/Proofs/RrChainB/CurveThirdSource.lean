module

public import CriticalCollapse.Proofs.RrChainB.CurveCutoff
public import CriticalCollapse.Proofs.Prio7.ConstructedThirdScalarLapse

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem Rrx294 RrChainA Rij276 GammaCe MiscBGB Ri211 RiEps

/-- RR-64-A (C4 and L), the physical third scalar error and signed
third lapse estimate on the whole prescribed matching curve. -/
theorem rr64A_sourceCurveThirdRows {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt d) L 0)^(-4/7:ℝ)
    ∃ C > 0, ∃ U > 0, ∃ e > 0,
    ∀ c : ℝ, c^2 = d →
    ∀ uIn ∈ Ico (-(min U uA)) (0:ℝ),
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let G := regionIEps uIn a c L eps
      let ce := cEps c eps
      ∃ D : NonCollapsingSolutionData a (epsilonSeam c L eps) eps L,
        D.domain = regionK (c^2) (curveCoeffEps c L 0) uIn ∧
        D.domainEps = G ∧
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
        HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
        (∀ v, (a,v) ∈ G →
          D.radiusEps (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
          D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) ∧
        let f := fun q => D.phiEps q - GarfExact.phi ce q
        let ell := logLapseError D.OmegaEpsSq ce
        let h₂ := fun v => eps*(2-eps)*
          (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
            partialV D.domain D.radius (a,v)-
            (partialV D.domain (partialV D.domain D.radius) (a,v)/
              partialV D.domain D.radius (a,v))^2)
        let h₃ := derivWithin h₂ (Icc a (epsilonSeam c L eps))
        ∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let X := |u|
          let Y := |p.2|
          let x := ce^2
          p ∈ G ∧
          |partialV G (partialV G (partialV G f)) p| ≤ C*(X^(x+1)*Y^(-x-2)) ∧
          |partialV G (partialV G (partialV G ell)) p-(if a < p.2 then h₃ p.2 else 0)| ≤
            C*(X^(x+1)*Y^(-x-2)) ∧
          |partialV G (partialV G (partialV G ell)) p| ≤
            C*(X^(x+1)*Y^(-x-2))+(if a < p.2 then |h₃ p.2| else 0) := by
  intro d uA
  obtain ⟨B,hB,_,_,S,_,U₀,hU₀,e₀,he₀,_,H⟩ := Prio7.r63b4_constructedThirdScalarLapse hn hL
  let U := min U₀ 1
  let eP := min (1/16:ℝ) (1/(16*(1+|Real.log |L|/Real.log 4|)))
  let e := min e₀ eP
  let C := max B S
  refine ⟨C,hB.trans_le (le_max_left _ _),U,lt_min hU₀ (by norm_num),e,
    lt_min he₀ (by dsimp [eP]; positivity),?_⟩
  intro c hc uIn hu eps he a G ce
  have hu₀ : uIn ∈ Ico (-U₀) 0 :=
    ⟨(neg_le_neg ((min_le_left U uA).trans (min_le_left U₀ 1))).trans hu.1,hu.2⟩
  have he₀' : eps ∈ Ioo (0:ℝ) (min e₀ (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_left e₀ eP)))
      (he.2.trans_le (min_le_right _ _))⟩
  have huP : uIn ∈ Ico (-(min 1 uA)) 0 :=
    ⟨(neg_le_neg (min_le_min_right _ (min_le_right U₀ 1))).trans hu.1,hu.2⟩
  have heP : eps ∈ Ioc 0 eP :=
    ⟨he.1,he.2.le.trans ((min_le_left _ _).trans (min_le_right e₀ eP))⟩
  obtain ⟨D,hDB,hDE,hDC,hData,hTrace,hRows⟩ := H c hc uIn hu₀ eps he₀'
  refine ⟨D,hDB,hDE,hDC,hData,hTrace,?_⟩
  intro f ell h₂ h₃ u hu' p X Y x
  have hp : p ∈ G := ((rr64A_sourceCurveCutoff hn hL).2 c hc uIn huP eps heP u hu').1
  obtain ⟨hf,_,hl⟩ := hRows p hp
  have hf' : |partialV G (partialV G (partialV G f)) p| ≤ C*(X^(x+1)*Y^(-x-2)) := by
    exact (hf.trans_eq (mul_assoc B _ _)).trans
      (mul_le_mul_of_nonneg_right (le_max_left B S) (by positivity))
  have hl' : |partialV G (partialV G (partialV G ell)) p-(if a < p.2 then h₃ p.2 else 0)| ≤
      C*(X^(x+1)*Y^(-x-2)) :=
    hl.trans (mul_le_mul_of_nonneg_right (le_max_right B S) (by positivity))
  refine ⟨hp,hf',hl',?_⟩
  let anomaly := if a < p.2 then h₃ p.2 else 0
  have hAbs : |anomaly| = (if a < p.2 then |h₃ p.2| else 0) := by
    by_cases ha : a < p.2 <;> simp [anomaly,ha]
  have hTriangle := abs_sub_le (partialV G (partialV G (partialV G ell)) p) anomaly 0
  simp only [sub_zero,hAbs] at hTriangle
  exact hTriangle.trans (add_le_add hl' le_rfl)

end CriticalCollapse.RrChainB
