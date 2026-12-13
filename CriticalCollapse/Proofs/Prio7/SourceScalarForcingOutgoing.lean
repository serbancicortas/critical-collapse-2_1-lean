module

public import CriticalCollapse.Proofs.Prio7.ConstructedFirstRadius
public import CriticalCollapse.Proofs.Prio7.LowerRegionIRows
public import CriticalCollapse.Proofs.Prio7.ScalarForcingOutgoingJet

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Rrx294 GammaCe MiscBGB Rij276 RiEps RrChainA

/-- R63B-4 K5a (RR-63B-STEPS §5.2). On the prescribed clipped
development, the differentiated scalar forcing has the source radius
and double-null weight. The outgoing endpoint stays within the domain. -/
theorem r63b4_constructedScalarForcingOutgoing {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ F > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n:ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∃ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧
      D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      (∀ v, (a,v) ∈ G →
        D.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      ∀ p ∈ G, p.1 < p.2 →
        |partialV G (scalarForcing G D.radiusEps ce) p| ≤
          F*D.radiusEps p*|p.1|^(ce^2)*|p.2|^(-ce^2-1) := by
  obtain ⟨B,hB,U₀,hU₀,e₀,he₀,heCap,H₀⟩ := r63b3_rowsOnPrescribedDevelopment hn hΛ
  obtain ⟨_,_,J,hJ,U₁,hU₁,e₁,he₁,_,H₁⟩ := r63b4_constructedFirstRadiusAndLapse hn hΛ
  obtain ⟨U₂,hU₂,H₂⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min U₀ (min U₁ U₂)
  let e := min e₀ (min e₁ (1/16))
  let M := 64*B
  let F := (2*M+(|Λ|/2)*M)+(2*M+J)+4*M
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨F,by dsimp [F]; positivity,U,lt_min hU₀ (lt_min hU₁ hU₂.1),
    e,lt_min he₀ (lt_min he₁ (by norm_num)),(min_le_left _ _).trans heCap,?_⟩
  intro c hc uIn hu eps he a G ce
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hu₀ := huAbs.trans (min_le_left U₀ _)
  have hu₁ : uIn ∈ Ico (-U₁) (0:ℝ) :=
    ⟨(neg_le_neg ((min_le_right U₀ _).trans (min_le_left U₁ U₂))).trans hu.1,hu.2⟩
  have hu₂ : uIn ∈ Ico (-U₂) (0:ℝ) :=
    ⟨(neg_le_neg ((min_le_right U₀ _).trans (min_le_right U₁ U₂))).trans hu.1,hu.2⟩
  have heMin := he.2.trans_le (min_le_left e (eps1 uIn))
  have heIn := he.2.trans_le (min_le_right e (eps1 uIn))
  have he₀' := heMin.trans_le (min_le_left e₀ _)
  have he₁' := heMin.trans_le ((min_le_right e₀ _).trans (min_le_left e₁ _))
  have he16 := heMin.trans_le ((min_le_right e₀ _).trans (min_le_right e₁ _))
  obtain ⟨hIn,_,hClosure⟩ := H₂ c hc uIn hu₂ eps ⟨he.1,lt_min he16 heIn⟩
  obtain ⟨D,hDB,hDG,hdB,hd,hCone,hFirst⟩ := H₁ c hc uIn hu₁ eps
    ⟨he.1,lt_min he₁' heIn⟩
  change D.domainEps = G at hDG
  have hLow := H₀ c hc uIn hu.2 hu₀ eps he.1 he₀' hIn D hDG hd hCone
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps :=
    hDG ▸ D.solutionEps
  have hG0 : G ⊆ D0 := r63b3srcClipped_epsD07 hΛ (uEps_neg he.1)
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.1.le he16.le
  have hce0 : 1/2 ≤ ce^2 := by linarith only [hShift.2.2.2.1]
  have hce1 : ce^2 ≤ 1 := hShift.2.2.2.2.1.trans hc₁.le
  refine ⟨D,hDB,hDG,hdB,hd,hCone,?_⟩
  intro p hp hOff
  obtain ⟨_,_,_,_,_,hLo,hHi,_,_,_,_,_,_,hV,_,hU,hErr,_,_,_,hΩ,_,_⟩ := hLow p hp
  let R := D.radiusEps p
  let X := (|p.1|/|p.2|)^(ce^2)
  let g := p.2-p.1
  have hg : 0 ≤ g := sub_nonneg.mpr hOff.le
  have hR : 0 < R := (div_pos (sub_pos.mpr hOff) (by norm_num : (0:ℝ) < 4)).trans_le hLo
  have hgap : g ≤ 4*R := by dsimp [g,R]; linarith only [hLo]
  have hBg : 2*R/3 ≤ radius p := by dsimp [R,radius]; linarith only [hHi]
  have hCap : R ≤ |p.1| := by
    rw [abs_of_neg (hOff.trans (hG0 hp).2)]
    dsimp [R]
    linarith only [hHi,hOff,(hG0 hp).2]
  have hg2 : g^2 ≤ (4*R)^2 := pow_le_pow_left₀ hg hgap 2
  have hg3 : g^3 ≤ (4*R)^3 := pow_le_pow_left₀ hg hgap 3
  have hUnit : B ≤ M := by dsimp [M]; linarith only [hB]
  have hV' : |partialV G D.radiusEps p-1/2| ≤ M*R^2*X := by
    refine hV.trans ?_
    calc
      B*(g^2*X) ≤ B*((4*R)^2*X) := by gcongr
      _ ≤ M*R^2*X := by dsimp only [M]; nlinarith only [show 0 ≤ B*R^2*X by positivity]
  have hU' : |partialU G D.radiusEps p+1/2| ≤ M*min (R^2*X) (R*|p.1|) := by
    refine hU.trans ?_
    rw [mul_min_of_nonneg _ _ hB.le,mul_min_of_nonneg _ _ hM.le]
    apply min_le_min
    · calc
        B*(g^2*X) ≤ B*((4*R)^2*X) := by gcongr
        _ ≤ M*(R^2*X) := by dsimp only [M]; nlinarith only [show 0 ≤ B*R^2*X by positivity]
    · calc
        B*(g*|p.1|) ≤ B*((4*R)*|p.1|) := by gcongr
        _ ≤ M*(R*|p.1|) := by dsimp only [M]; nlinarith only [show 0 ≤ B*R*|p.1| by positivity]
  have hR' : |R-radius p| ≤ M*min (R^3*X) (R^2*|p.1|) := by
    refine hErr.trans ?_
    rw [mul_min_of_nonneg _ _ hB.le,mul_min_of_nonneg _ _ hM.le]
    apply min_le_min
    · calc
        B*(g^3*X) ≤ B*((4*R)^3*X) := by gcongr
        _ = M*(R^3*X) := by dsimp only [M]; ring
    · calc
        B*(g^2*|p.1|) ≤ B*((4*R)^2*|p.1|) := by gcongr
        _ ≤ M*(R^2*|p.1|) := by dsimp only [M]; nlinarith only [show 0 ≤ B*R^2*|p.1| by positivity]
  exact r63b4_scalarForcingOutgoingDerivative (LocRi191.gtContU_solution_two hs)
    hG0 hp (hClosure hp) hOff hce0 hce1 hM.le hJ.le hR hBg hCap
    (hΩ.trans (mul_le_mul_of_nonneg_right hUnit (by positivity : 0 ≤ X)))
    hV' hU' hR' (hFirst p hp).2.2.2.2.2.2.2.1

end CriticalCollapse.Prio7
