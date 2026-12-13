module

public import CriticalCollapse.Proofs.BnChainD.BulkLowerBounds
public import CriticalCollapse.Proofs.GtCt14d.JetBounds

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainD
open Set GtCt14 GGGou2

/-- Graph node BNC09-07: the first jet of
omega_uv is bounded directly by the frozen wave equation and second
jets of the squared lapse and scalar. Neither third pure-u lapse nor
any derivative of the transported omega_uu is an input. -/
theorem bnc0907_mixed_lapse_first_jet {D : Set (ℝ × ℝ)}
    {Λ C : ℝ} {Ω r φ : ℝ × ℝ → ℝ} (hC : 0 ≤ C)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hΩ : JetDist 2 D Ω (fun _ => 0) C)
    (hφ : JetDist 2 D φ (fun _ => 0) C) :
    JetDist 1 D (partialU D (partialV D (fun q => Real.log (Ω q))))
      (fun _ => 0) (2*C*C+|Λ/2| *C) := by
  have cu := (Calc.contDiffOn_partialU hs.2.1 hs.2.2.2.2.1).of_le
    (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have cv := (Calc.contDiffOn_partialV hs.2.1 hs.2.2.2.2.1).of_le
    (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have bu : JetDist 1 D (partialU D φ) (fun _ => 0) C := hφ.pd_zero true
  have bv : JetDist 1 D (partialV D φ) (fun _ => 0) C := hφ.pd_zero false
  have bp := jetBound_mul hs.2.1 hC hC cu cv bu bv
  have bn := jetDist_neg hs.2.1 (cu.mul cv) contDiffOn_const bp
  have bl := jetDist_const_mul hs.2.1 (hs.2.2.1.of_le (by norm_num))
    contDiffOn_const hΩ.lower (Λ/2)
  have ba := jetDist_add hs.2.1 (cu.mul cv).neg contDiffOn_const
    (contDiffOn_const.mul (hs.2.2.1.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num))) contDiffOn_const bn bl
  have he : EqOn
      (fun q => -(partialU D φ q*partialV D φ q)+(Λ/2)*Ω q)
      (partialU D (partialV D (fun q => Real.log (Ω q)))) D := by
    intro p hp
    linarith [(hs.2.2.2.2.2.2 p hp).2.2.1]
  simpa only [pow_one,neg_zero,mul_zero,add_zero] using
    ba.congr he (fun _ _ => by simp)

/-- Graph node BNC09-07: every component
asserted uniformly Lipschitz in the bulk has one common constant
from the available xi-heavy rows, second-order bounds and the frozen
equations. The singular scalar source G uses its literal denominator
2r. These are analytic source rows to be supplied by the full source
exports; no equicontinuity of an unknown second-u jet is assumed. -/
theorem bnc0907_all_lipschitz_rows {D : Set (ℝ × ℝ)}
    {Λ C ρ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hD : Convex ℝ D) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (hcl : D ⊆ closure (interior D))
    (hrad : ∀ p ∈ D, ρ ≤ r p)
    (hΩ : JetDist 2 D Ω (fun _ => 0) C)
    (hr : JetDist 2 D r (fun _ => 0) C)
    (hφ : JetDist 2 D φ (fun _ => 0) C)
    (hω : JetDist 2 D (fun q => Real.log (Ω q)) (fun _ => 0) C)
    (hthird : ∀ p ∈ D,
      |partialU D (partialU D (partialU D r)) p| ≤ C ∧
      |partialU D (partialV D (partialV D r)) p| ≤ C ∧
      |partialV D (partialV D (partialV D r)) p| ≤ C ∧
      |partialU D (partialV D (partialV D φ)) p| ≤ C ∧
      |partialV D (partialV D (partialV D φ)) p| ≤ C ∧
      |partialV D (partialV D (partialV D (fun q => Real.log (Ω q)))) p| ≤ C) :
    let B := max (1+C+3*C^2/ρ+|Λ| * C^2) (max C (2*C*C+|Λ/2| * C));
    let L : NNReal := ⟨2*B,by
      have : C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
      positivity⟩;
      LipschitzOnWith L (partialV D (partialV D φ)) D ∧
      LipschitzOnWith L (partialV D (partialV D (fun q => Real.log (Ω q)))) D ∧
      LipschitzOnWith L (partialU D (partialV D (fun q => Real.log (Ω q)))) D ∧
      LipschitzOnWith L
        (fun p => -(partialU D r p*partialV D φ p+partialV D r p*partialU D φ p)/(2*r p)) D ∧
      LipschitzOnWith L (partialU D (partialU D r)) D ∧
      LipschitzOnWith L (partialU D (partialV D r)) D ∧
      LipschitzOnWith L (partialV D (partialV D r)) D := by
  let ω := fun q => Real.log (Ω q)
  have cw : ContDiffOn ℝ 3 ω D := hs.2.2.1.log
    (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have cr : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have cp := hs.2.2.2.2.1
  let A := 1+C+3*C^2/ρ+|Λ| *C^2
  let B := max A (max C (2*C*C+|Λ/2| *C))
  have ha := bnc0907_actual_lower_first_jets hC hρ hs hcl hrad hΩ hr hφ
    (fun p hp => ⟨(hthird p hp).1,(hthird p hp).2.1,(hthird p hp).2.2.2.1⟩)
  have hAB : A ≤ B := le_max_left _ _
  have hCB : C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hWB : 2*C*C+|Λ/2| *C ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB : 0 ≤ B := hC.trans hCB
  have bw := (bnc0907_mixed_lapse_first_jet hC hs hΩ hφ).mono hWB
  have secondV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D)
      (hb : JetDist 2 D f (fun _ => 0) C)
      (huv : ∀ p ∈ D, |partialU D (partialV D (partialV D f)) p| ≤ B)
      (hvv : ∀ p ∈ D, |partialV D (partialV D (partialV D f)) p| ≤ C) :
      ContDiffOn ℝ 1 (partialV D (partialV D f)) D ∧
      JetDist 1 D (partialV D (partialV D f)) (fun _ => 0) B := by
    refine ⟨Calc.contDiffOn_partialV hs.2.1 (Calc.contDiffOn_partialV hs.2.1 hf),?_⟩
    rw [jetDist_zero_succ]
    refine ⟨fun p hp => ?_,jetDist_zero_of_bound huv,
      jetDist_zero_of_bound (fun p hp => (hvv p hp).trans hCB)⟩
    simpa [Loc4b.pd] using (((hb.pd_zero false).pd_zero false).zero p hp).trans hCB
  have rVV := secondV cr hr (fun p hp => (hthird p hp).2.1.trans hCB)
    (fun p hp => (hthird p hp).2.2.1)
  have pVV := secondV cp hφ (fun p hp => (hthird p hp).2.2.2.1.trans hCB)
    (fun p hp => (hthird p hp).2.2.2.2.1)
  have wVV := secondV cw hω (fun p hp => by
      have he := wordPartial_eq_canonical hs.2.1 hcl [false,true,false] cw (by simp) hp
      have he' : partialV D (partialU D (partialV D ω)) p=
          partialU D (partialV D (partialV D ω)) p := by
        simpa [wordPartial,Function.iterate_succ_apply] using he
      rw [← he']
      simpa only [sub_zero] using (jetDist_zero_succ.mp bw).2.2 p hp)
    (fun p hp => (hthird p hp).2.2.2.2.2)
  have lip {f : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ 1 f D)
      (bf : JetDist 1 D f (fun _ => 0) B) : LipschitzOnWith ⟨2*B,by positivity⟩ f D :=
    LipschitzOnWith.of_dist_le_mul (fun p hp q hq =>
      bnc05_first_jet_lipschitz hD hB cf bf p hp q hq)
  have low (i : Fin 9) := lip ((ha.2 i).1) ((ha.2 i).2.mono hAB)
  have mixedω := lip
    (Calc.contDiffOn_partialU hs.2.1 (Calc.contDiffOn_partialV hs.2.1 cw)) bw
  have source : LipschitzOnWith ⟨2*B,by positivity⟩
      (fun p => -(partialU D r p*partialV D φ p+partialV D r p*partialU D φ p)/(2*r p)) D := by
    have he : EqOn
        (fun p => -(partialU D r p*partialV D φ p+partialV D r p*partialU D φ p)/(2*r p))
        (partialU D (partialV D φ)) D := by
      intro p hp
      have hz : r p ≠ 0 := (hρ.trans_le (hrad p hp)).ne'
      symm
      apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hz)).mpr
      linarith [(hs.2.2.2.2.2.2 p hp).1]
    intro p hp q hq
    rw [he hp,he hq]
    exact low 7 hp hq
  exact ⟨lip pVV.1 pVV.2,lip wVV.1 wVV.2,mixedω,source,
    low 3,low 4,lip rVV.1 rVV.2⟩

end CriticalCollapse.BnChainD
