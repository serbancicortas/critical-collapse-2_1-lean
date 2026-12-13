module

public import CriticalCollapse.Proofs.RrChainB.CBootstrapSource
public import CriticalCollapse.Proofs.RrChainB.I2SourceUniform

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §§2.3–2.6):
the entire improved scalar chain follows from the prescribed source
solutions at the exact absorption threshold. The C and C2 constants
precede the admissible cone, epsilon and all source fields. -/
private theorem rr63Dc2I2_sourceForParameter {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ uRR > 0, ∃ epsRR > 0, ∀ c : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∃ C > 0, ∃ C2 > 0,
        ∀ uIn ∈ Ico (-uRR) (0:ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
        ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
        ∀ T : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
        T.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
        T.domainEps = regionIEps uIn (uEps eps) c L eps →
        HasCenterData T.domain (phiCenterLog c) T.OmegaSq T.radius T.phi →
        HasCenterData T.domainEps (phiCenterLog ((1-eps)*c)) T.OmegaEpsSq T.radiusEps T.phiEps →
        let D := T.domainEps
        let f := scalarDifference T.phi T.phiEps eps
        let Z := fun q : ℝ × ℝ => |q.1|^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta)
        ∀ p ∈ D,
          deltaEnergy D f (uEps eps) p ≤ C*theta⁻¹^2*eps^2*(T.radius p)^5*(Z p)^2 ∧
          |f p| ≤ C*eps*theta⁻¹*min ((T.radius p)^3*Z p) ((T.radius p)^2*Z p*|p.2|) ∧
          |partialV D f p| ≤ C*eps*theta⁻¹*(T.radius p)^2*Z p ∧
          |partialU D f p| ≤ C*eps*theta⁻¹*(T.radius p)^2*Z p ∧
          |partialU D (partialV D f) p| ≤ C*eps*theta⁻¹*T.radius p*Z p := by
  obtain ⟨BC,hBC,uRR,huRR,epsRR,heRR,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨K,hK,UM,hUM,eM,heM,HM⟩ := rr63Db_sourceMixedFromCBounds hn hL BC theta hBC.le ht
  obtain ⟨UA,hUA,hUA1,HA⟩ := rr_admissibleRange heM
  let U₀ := min uRR (min UM UA)
  have hU₀ : 0 < U₀ := lt_min huRR (lt_min hUM hUA)
  refine ⟨uRR,huRR,epsRR,heRR,?_⟩
  intro c hc
  obtain ⟨C,hC,U,hU,hU₀',HF⟩ :=
    rr63Dc2I2_fullFromMixedPointwise (epsRR := epsRR) hn hL hc ht hU₀ K hK
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hp : 0 < 2-c^2*(c^2+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hc1) (show 0 < c^2+2 by positivity)]
  obtain ⟨C2,hC2,HT⟩ := rr63Dc2I2_thresholdOfCutoff hU hp
  refine ⟨C,hC,C2,hC2,?_⟩
  intro uIn hu hsmall eps he T hdomB hdomE hdB hdE D f Z p hpD
  have hcut : |uIn| ≤ U := (HT uIn).mp hsmall
  have huU : uIn ∈ Ico (-U) 0 := ⟨by rw [abs_of_neg hu.2] at hcut; linarith only [hcut],hu.2⟩
  have lift {W : ℝ} (hW : U₀ ≤ W) : uIn ∈ Ico (-W) 0 :=
    ⟨by linarith only [huU.1,hU₀',hW],hu.2⟩
  have hu₀ : uIn ∈ Ico (-U₀) 0 := lift le_rfl
  have huM : uIn ∈ Ico (-UM) 0 := lift ((min_le_right _ _).trans (min_le_left _ _))
  have huA : uIn ∈ Ico (-UA) 0 := lift ((min_le_right _ _).trans (min_le_right _ _))
  have he1 := he.2.trans_le (min_le_right _ _)
  have heM' : eps ∈ Ioo 0 (min eM (eps1 uIn)) :=
    ⟨he.1,lt_min (HA uIn eps huA he.1 he1) he1⟩
  apply HF uIn hu₀ huU eps he T hdomB hdomE hdB hdE
  · apply HM c uIn eps hc huM heM' T hdomB hdomE hdB hdE
    intro q hq
    have H := HC c hc uIn hu eps he T hdomB hdomE hdB hdE q hq
    have hqR : q ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hq
    have hqu := hqR.2.1.trans_lt (uEps_neg he.1)
    have hq1 : |q.1| ≤ 1 := by
      rw [abs_of_neg hqu]
      linarith only [hqR.1,huA.1,hUA1]
    have htheta : 1/(40*(n:ℝ)) = (1-c^2)/20 := by rw [hc]; field_simp; ring
    have hexp : 0 ≤ 2-c^2*(c^2+1)-4*theta := by
      rw [htheta] at ht
      nlinarith only [ht.2,hc1,sq_nonneg (1-c^2)]
    have hW := Real.rpow_le_one (abs_nonneg q.1) hq1 hexp
    refine ⟨H.2.1.trans ?_,H.2.2.1,H.2.2.2.2⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hW (mul_nonneg hBC.le he.1.le)
  · exact hpD

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §§2.3–2.6):
the entire improved scalar chain follows from the prescribed source
solutions at the exact absorption threshold. The C and C2 constants
precede the choice of sign of c, admissible cone, epsilon and all source fields. -/
theorem rr63Dc2I2_uniformSourceContract {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ uRR > 0, ∃ epsRR > 0, ∃ C > 0, ∃ C2 > 0, ∀ c : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
        ∀ uIn ∈ Ico (-uRR) (0:ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
        ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
        ∀ T : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
        T.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
        T.domainEps = regionIEps uIn (uEps eps) c L eps →
        HasCenterData T.domain (phiCenterLog c) T.OmegaSq T.radius T.phi →
        HasCenterData T.domainEps (phiCenterLog ((1-eps)*c)) T.OmegaEpsSq T.radiusEps T.phiEps →
        let D := T.domainEps
        let f := scalarDifference T.phi T.phiEps eps
        let Z := fun q : ℝ × ℝ => |q.1|^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta)
        ∀ p ∈ D,
          deltaEnergy D f (uEps eps) p ≤ C*theta⁻¹^2*eps^2*(T.radius p)^5*(Z p)^2 ∧
          |f p| ≤ C*eps*theta⁻¹*min ((T.radius p)^3*Z p) ((T.radius p)^2*Z p*|p.2|) ∧
          |partialV D f p| ≤ C*eps*theta⁻¹*(T.radius p)^2*Z p ∧
          |partialU D f p| ≤ C*eps*theta⁻¹*(T.radius p)^2*Z p ∧
          |partialU D (partialV D f) p| ≤ C*eps*theta⁻¹*T.radius p*Z p := by
  obtain ⟨uRR,huRR,epsRR,heRR,H⟩ := rr63Dc2I2_sourceForParameter hn hL ht
  let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let a := Real.sqrt d
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ d := div_nonneg (by linarith only [hnR]) (by positivity)
  have ha : a^2 = d := Real.sq_sqrt hd
  obtain ⟨Cpos,hCpos,Tpos,hTpos,Hpos⟩ := H a ha
  obtain ⟨Cneg,hCneg,Tneg,hTneg,Hneg⟩ := H (-a) (by simpa only [neg_sq] using ha)
  let C := max Cpos Cneg
  let C2 := max Tpos Tneg
  have hC : 0 < C := hCpos.trans_le (le_max_left _ _)
  have hC2 : 0 < C2 := hTpos.trans_le (le_max_left _ _)
  refine ⟨uRR,huRR,epsRR,heRR,C,hC,C2,hC2,?_⟩
  intro c hc uIn hu hsmall eps he S hdomB hdomE hdB hdE D f Z p hp
  have hThreshold {T : ℝ} (hT : 0 < T) (hTC : T ≤ C2) :
      |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*T) :=
    hsmall.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hE0 : 0 ≤ deltaEnergy D f (uEps eps) p := add_nonneg
    (intervalIntegral.integral_nonneg hpR.2.2.1 (fun _ _ => sq_nonneg _))
    (intervalIntegral.integral_nonneg (le_min hpR.2.2.1 hpR.2.1) (fun _ _ => sq_nonneg _))
  have hgrow {K : ℝ} (hK : 0 < K) (hKC : K ≤ C)
      (hE : deltaEnergy D f (uEps eps) p ≤ K*theta⁻¹^2*eps^2*(S.radius p)^5*(Z p)^2)
      (hf : |f p| ≤ K*eps*theta⁻¹*min ((S.radius p)^3*Z p) ((S.radius p)^2*Z p*|p.2|))
      (hV : |partialV D f p| ≤ K*eps*theta⁻¹*(S.radius p)^2*Z p)
      (hU : |partialU D f p| ≤ K*eps*theta⁻¹*(S.radius p)^2*Z p)
      (hUV : |partialU D (partialV D f) p| ≤ K*eps*theta⁻¹*S.radius p*Z p) :
      deltaEnergy D f (uEps eps) p ≤ C*theta⁻¹^2*eps^2*(S.radius p)^5*(Z p)^2 ∧
      |f p| ≤ C*eps*theta⁻¹*min ((S.radius p)^3*Z p) ((S.radius p)^2*Z p*|p.2|) ∧
      |partialV D f p| ≤ C*eps*theta⁻¹*(S.radius p)^2*Z p ∧
      |partialU D f p| ≤ C*eps*theta⁻¹*(S.radius p)^2*Z p ∧
      |partialU D (partialV D f) p| ≤ C*eps*theta⁻¹*S.radius p*Z p := by
    have hPos {x w : ℝ} (hx : 0 ≤ x) (hw : x ≤ K*w) : 0 ≤ w := by
      by_contra! hlt
      exact (not_lt_of_ge (hx.trans hw)) (mul_neg_of_pos_of_neg hK hlt)
    have hPos1 : 0 ≤ theta⁻¹^2*eps^2*(S.radius p)^5*(Z p)^2 :=
      hPos hE0 (by simpa only [mul_assoc] using hE)
    have hPos2 : 0 ≤ eps*theta⁻¹*min ((S.radius p)^3*Z p) ((S.radius p)^2*Z p*|p.2|) :=
      hPos (abs_nonneg _) (by simpa only [mul_assoc] using hf)
    have hPos3 : 0 ≤ eps*theta⁻¹*(S.radius p)^2*Z p :=
      hPos (abs_nonneg _) (by simpa only [mul_assoc] using hV)
    have hPos4 : 0 ≤ eps*theta⁻¹*S.radius p*Z p :=
      hPos (abs_nonneg _) (by simpa only [mul_assoc] using hUV)
    refine ⟨hE.trans ?_,hf.trans ?_,hV.trans ?_,hU.trans ?_,hUV.trans ?_⟩
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hKC hPos1
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hKC hPos2
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hKC hPos3
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hKC hPos3
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hKC hPos4
  have hsign : c = a ∨ c = -a := by
    have hzero : (c-a)*(c+a) = 0 := by nlinarith only [hc,ha]
    rcases mul_eq_zero.mp hzero with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases hsign with h | h
  · subst c
    obtain ⟨hE,hf,hV,hU,hUV⟩ :=
      Hpos uIn hu (hThreshold hTpos (le_max_left _ _)) eps he S hdomB hdomE hdB hdE p hp
    exact hgrow hCpos (le_max_left _ _) hE hf hV hU hUV
  · subst c
    obtain ⟨hE,hf,hV,hU,hUV⟩ :=
      Hneg uIn hu (hThreshold hTneg (le_max_right _ _)) eps he S hdomB hdomE hdB hdE p hp
    exact hgrow hCneg (le_max_right _ _) hE hf hV hU hUV

end CriticalCollapse.RrChainB
