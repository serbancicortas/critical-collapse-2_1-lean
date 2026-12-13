module

public import CriticalCollapse.Proofs.GtChain176.Scalar
public import CriticalCollapse.Proofs.GtChain176.JetTools

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b

/-- Graph node C3-HOL: the scalar transport
coefficient has uniformly bounded jets from the radius gap and radius jets.
The constant is fixed before the domain, field and null direction. -/
theorem c3Hol_scalarCoeff_uniform (n : ℕ) (r₀ K : ℝ) (hr₀ : 0 < r₀) (hK : 0 ≤ K) :
    ∃ B ≥ 0, ∀ (Q : Set (ℝ × ℝ)), UniqueDiffOn ℝ Q →
      ∀ r : ℝ × ℝ → ℝ, ContDiffOn ℝ (n+1 : ℕ) r Q →
      JetDist (n+1) Q r (fun _ => 0) K → (∀ p ∈ Q, r₀ ≤ r p) →
      ∀ d : Bool, JetDist n Q (scalarCoeff Q d r) (fun _ => 0) B := by
  obtain ⟨Bi,hBi,hi⟩ := gt22_inverseJets_uniform n r₀ K hr₀ hK
  refine ⟨|(-1/2 : ℝ)| * (2^n*K*Bi),by positivity,?_⟩
  intro Q hQ r cr br hr d
  have crN : ContDiffOn ℝ n r Q := cr.of_le (by norm_cast; omega)
  have ci := crN.inv (fun p hp => (hr₀.trans_le (hr p hp)).ne')
  have bc := jetBound_mul hQ hK hBi (pd_contDiffOn hQ cr (!d)) ci
    (br.pd_zero (!d)) (hi Q hQ r crN br.lower hr)
  have h := jetDist_const_mul hQ ((pd_contDiffOn hQ cr (!d)).mul ci) contDiffOn_const bc (-1/2)
  apply h.congr (fun p hp => ?_) (fun _ _ => by simp)
  dsimp only [scalarCoeff, Pi.inv_apply]
  field_simp [(hr₀.trans_le (hr p hp)).ne']

/-- Graph node C3-HOL, scalar coefficient and
remainder bounds. Only the C³ scalar and C⁴ radius sup norms and radius
gap enter the constant, which precedes every domain and field. -/
theorem c3Hol_scalarRemainder_uniform (r₀ K : ℝ) (hr₀ : 0 < r₀) (hK : 0 ≤ K) :
    ∃ B ≥ 0, ∀ (Q : Set (ℝ × ℝ)), UniqueDiffOn ℝ Q →
      ∀ r φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 4 r Q → ContDiffOn ℝ 3 φ Q →
      JetDist 4 Q r (fun _ => 0) K → JetDist 3 Q φ (fun _ => 0) K →
      (∀ p ∈ Q, r₀ ≤ r p) →
      ∀ d : Bool, JetDist 3 Q (scalarCoeff Q d r) (fun _ => 0) B ∧
        JetDist 1 Q (scalarRemainder3 Q d r φ) (fun _ => 0) B := by
  obtain ⟨A,hA,hcoef⟩ := c3Hol_scalarCoeff_uniform 3 r₀ K hr₀ hK
  let F := (2^2)*A*K+(2^2)*A*K
  let R₂ := ((2^2)*A*K+(2^2)*A*K)+(2^2)*A*F
  let R₃ := (2^1)*A*K+R₂
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hR₂ : 0 ≤ R₂ := by dsimp [R₂]; positivity
  have hR₃ : 0 ≤ R₃ := by dsimp [R₃]; positivity
  refine ⟨A+R₃,by positivity,?_⟩
  intro Q hQ r φ cr cp br bp hr d
  have hrad : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hr p hp)
  have ca (b : Bool) : ContDiffOn ℝ 3 (scalarCoeff Q b r) Q :=
    c3Hol_scalarCoeff_regular hQ cr hrad b
  have cφ (b : Bool) : ContDiffOn ℝ 2 (pd Q b φ) Q := pd_contDiffOn hQ cp b
  have ba (b : Bool) : JetDist 3 Q (scalarCoeff Q b r) (fun _ => 0) A := by
    exact hcoef Q hQ r (by simpa using cr) br hr b
  have hreg := c3Hol_scalarRemainders_regular hQ cr cp hrad
  have bf : JetDist 2 Q (phiForcing Q r φ) (fun _ => 0) F := by
    have b1 := jetBound_mul hQ hA hK ((ca d).of_le (by norm_num)) (cφ d)
      (ba d).lower (bp.pd_zero d)
    have b2 := jetBound_mul hQ hA hK ((ca (!d)).of_le (by norm_num)) (cφ (!d))
      (ba (!d)).lower (bp.pd_zero (!d))
    have hh := c3Hol_jet_add hQ (((ca d).of_le (by norm_num)).mul (cφ d))
      (((ca (!d)).of_le (by norm_num)).mul (cφ (!d))) b1 b2
    apply hh.congr (fun p _ => (c3Hol_scalarForcing_eq Q d r φ p).symm) (fun _ _ => rfl)
  have br2 : JetDist 2 Q (scalarRemainder2 Q d r φ) (fun _ => 0) R₂ := by
    have b1 := jetBound_mul hQ hA hK (pd_contDiffOn hQ (ca d) d) (cφ d)
      ((ba d).pd_zero d) (bp.pd_zero d)
    have b2 := jetBound_mul hQ hA hK (pd_contDiffOn hQ (ca (!d)) d) (cφ (!d))
      ((ba (!d)).pd_zero d) (bp.pd_zero (!d))
    have b3 := jetBound_mul hQ hA hF ((ca (!d)).of_le (by norm_num)) hreg.1
      (ba (!d)).lower bf
    exact c3Hol_jet_add hQ
      (((pd_contDiffOn hQ (ca d) d).mul (cφ d)).add ((pd_contDiffOn hQ (ca (!d)) d).mul (cφ (!d))))
      (((ca (!d)).of_le (by norm_num)).mul hreg.1)
      (c3Hol_jet_add hQ ((pd_contDiffOn hQ (ca d) d).mul (cφ d))
        ((pd_contDiffOn hQ (ca (!d)) d).mul (cφ (!d))) b1 b2) b3
  have br3 : JetDist 1 Q (scalarRemainder3 Q d r φ) (fun _ => 0) R₃ := by
    exact c3Hol_jet_add hQ
      (((pd_contDiffOn hQ (ca d) d).of_le (by norm_num)).mul (pd_contDiffOn hQ (cφ d) d))
      (pd_contDiffOn hQ (hreg.2 d).1 d)
      (jetBound_mul hQ hA hK ((pd_contDiffOn hQ (ca d) d).of_le (by norm_num))
        (pd_contDiffOn hQ (cφ d) d) ((ba d).pd_zero d).lower ((bp.pd_zero d).pd_zero d))
      (br2.pd_zero d)
  exact ⟨(ba d).mono (by linarith),br3.mono (by linarith)⟩

end CriticalCollapse.GtChain176
