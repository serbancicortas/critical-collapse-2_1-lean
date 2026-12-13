module

public import CriticalCollapse.Proofs.BnChainD.BulkFromLimit
public import CriticalCollapse.Proofs.BnChainD.FiniteJets
public import CriticalCollapse.Proofs.BnChainC.MixedSources

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainD
open Set GtCt14 GGGou2

/-- Graph node BNC09-07: the lower
nine-vector has a uniform size and Lipschitz bound from first jets
of its components. This applies only to the lower fields; neither
transported pure second-u scalar nor lapse field is a component. -/
theorem bnc0907_lower_vector_bounds {D : Set (ℝ × ℝ)}
    (hD : Convex ℝ D) {Ω r φ : ℝ × ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i : Fin 9, ContDiffOn ℝ 1 (fun p => bnc0907LowerJet D Ω r φ p i) D)
    (hb : ∀ i : Fin 9, JetDist 1 D (fun p => bnc0907LowerJet D Ω r φ p i) (fun _ => 0) C) :
    (∀ p ∈ D, ‖bnc0907LowerJet D Ω r φ p‖ ≤ C) ∧
    ∀ p ∈ D, ∀ q ∈ D,
      dist (bnc0907LowerJet D Ω r φ p) (bnc0907LowerJet D Ω r φ q) ≤ 2*C*dist p q := by
  constructor
  · intro p hp
    apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    simpa only [Real.norm_eq_abs,sub_zero] using (hb i).zero p hp
  · intro p hp q hq
    apply (dist_pi_le_iff (by positivity : 0 ≤ 2*C*dist p q)).mpr
    intro i
    exact bnc05_first_jet_lipschitz hD hC (hc i) (hb i) p hp q hq

/-- Graph node BNC09-07: derive the
first-jet bounds for the actual lower vector from second-order
field bounds and the three source third rows. The missing scalar
uuv and radius uuv rows follow from the frozen equations. Within-
domain commutation supplies the other mixed orders. No pure third-u
scalar or log-lapse bound is required. -/
theorem bnc0907_actual_lower_first_jets {D : Set (ℝ × ℝ)}
    {Λ C ρ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (hcl : D ⊆ closure (interior D))
    (hr : ∀ p ∈ D, ρ ≤ r p)
    (hΩ : JetDist 2 D Ω (fun _ => 0) C)
    (hrb : JetDist 2 D r (fun _ => 0) C)
    (hφ : JetDist 2 D φ (fun _ => 0) C)
    (hthird : ∀ p ∈ D,
      |partialU D (partialU D (partialU D r)) p| ≤ C ∧
      |partialU D (partialV D (partialV D r)) p| ≤ C ∧
      |partialU D (partialV D (partialV D φ)) p| ≤ C) :
    0 < 1+C+3*C^2/ρ+|Λ| * C^2 ∧
      ∀ i : Fin 9, ContDiffOn ℝ 1 (fun p => bnc0907LowerJet D Ω r φ p i) D ∧
        JetDist 1 D (fun p => bnc0907LowerJet D Ω r φ p i) (fun _ => 0)
          (1+C+3*C^2/ρ+|Λ| * C^2) := by
  let B := 1+C+3*C^2/ρ+|Λ| *C^2
  have hB : 0 < B := by dsimp only [B]; positivity
  have hCB : C ≤ B := by dsimp only [B]; linarith [div_nonneg (by positivity : 0 ≤ 3*C^2) hρ.le, mul_nonneg (abs_nonneg Λ) (sq_nonneg C)]
  have hSB : 3*C^2/ρ ≤ B := by dsimp only [B]; linarith [mul_nonneg (abs_nonneg Λ) (sq_nonneg C)]
  have hRB : |Λ| *C^2 ≤ B := by dsimp only [B]; linarith [div_nonneg (by positivity : 0 ≤ 3*C^2) hρ.le]
  have cbΩ := hs.2.2.1
  have cbr := hs.2.2.2.1.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have cbφ := hs.2.2.2.2.1
  have bound {f : ℝ × ℝ → ℝ} (hf : JetDist 2 D f (fun _ => 0) C)
      (w : List Bool) (hw : w.length ≤ 2) {p : ℝ × ℝ} (hp : p ∈ D) :
      |wordPartial D w f p| ≤ C := GtCore148.gt22_words_of_jetDist w hf hw p hp
  have sourceφ (p : ℝ × ℝ) (hp : p ∈ D) :
      |partialU D (partialU D (partialV D φ)) p| ≤ 3*C^2/ρ := by
    apply BnChainC.bnc08_scalar_uuv_bound hC hρ hs hp (hr p hp)
    all_goals first
      | exact bound hrb [true] (by simp) hp
      | exact bound hrb [false] (by simp) hp
      | exact bound hrb [true,true] (by simp) hp
      | exact bound hrb [true,false] (by simp) hp
      | exact bound hφ [true] (by simp) hp
      | exact bound hφ [false] (by simp) hp
      | exact bound hφ [true,true] (by simp) hp
      | exact bound hφ [true,false] (by simp) hp
  have sourcer (p : ℝ × ℝ) (hp : p ∈ D) :
      |partialU D (partialU D (partialV D r)) p| ≤ |Λ| *C^2 :=
    BnChainC.bnc08_radius_uuv_bound hC hs hp
      (bound hrb [] (by simp) hp) (bound hΩ [] (by simp) hp)
      (bound hrb [true] (by simp) hp) (bound hΩ [true] (by simp) hp)
  have commute {f : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ 3 f D)
      (w : List Bool) (hw : w.length=3) {p : ℝ × ℝ} (hp : p ∈ D) :=
    GGGou2.wordPartial_eq_canonical hs.2.1 hcl w cf (by simp [hw]) hp
  have jrUU : JetDist 1 D (partialU D (partialU D r)) (fun _ => 0) B := by
    rw [jetDist_zero_succ]
    refine ⟨fun p hp => (bound hrb [true,true] (by simp) hp).trans hCB,
      jetDist_zero_of_bound (fun p hp => (hthird p hp).1.trans hCB),jetDist_zero_of_bound ?_⟩
    intro p hp
    have he := commute cbr [false,true,true] (by simp) hp
    change |partialV D (partialU D (partialU D r)) p| ≤ B
    have he' : partialV D (partialU D (partialU D r)) p =
        partialU D (partialU D (partialV D r)) p := by
      simpa [wordPartial,Function.iterate_succ_apply] using he
    rw [he']
    exact (sourcer p hp).trans hRB
  have mixed {f : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ 3 f D)
      (hb : JetDist 2 D f (fun _ => 0) C)
      (huv : ∀ p ∈ D, |partialU D (partialU D (partialV D f)) p| ≤ B)
      (hvv : ∀ p ∈ D, |partialU D (partialV D (partialV D f)) p| ≤ C) :
      JetDist 1 D (partialU D (partialV D f)) (fun _ => 0) B := by
    rw [jetDist_zero_succ]
    refine ⟨fun p hp => (bound hb [true,false] (by simp) hp).trans hCB,
      jetDist_zero_of_bound huv,jetDist_zero_of_bound ?_⟩
    intro p hp
    have he := commute cf [false,true,false] (by simp) hp
    have he' : partialV D (partialU D (partialV D f)) p =
        partialU D (partialV D (partialV D f)) p := by
      simpa [wordPartial,Function.iterate_succ_apply] using he
    change |partialV D (partialU D (partialV D f)) p| ≤ B
    rw [he']
    exact (hvv p hp).trans hCB
  have jrUV := mixed cbr hrb (fun p hp => (sourcer p hp).trans hRB)
    (fun p hp => (hthird p hp).2.1)
  have jpUV := mixed cbφ hφ (fun p hp => (sourceφ p hp).trans hSB)
    (fun p hp => (hthird p hp).2.2)
  have low {f : ℝ × ℝ → ℝ} (hf : JetDist 2 D f (fun _ => 0) C) (b : Bool) :
      JetDist 1 D (Loc4b.pd D b f) (fun _ => 0) B :=
    (hf.pd_zero b).mono hCB
  refine ⟨hB,?_⟩
  intro i
  constructor
  · have cu (f : ℝ × ℝ → ℝ) (cf : ContDiffOn ℝ 3 f D) :=
      Calc.contDiffOn_partialU hs.2.1 cf
    have cv (f : ℝ × ℝ → ℝ) (cf : ContDiffOn ℝ 3 f D) :=
      Calc.contDiffOn_partialV hs.2.1 cf
    fin_cases i
    · exact cbr.of_le (by norm_num)
    · exact (cu r cbr).of_le (by norm_num)
    · exact (cv r cbr).of_le (by norm_num)
    · exact Calc.contDiffOn_partialU hs.2.1 (cu r cbr)
    · exact Calc.contDiffOn_partialU hs.2.1 (cv r cbr)
    · exact (cu φ cbφ).of_le (by norm_num)
    · exact (cv φ cbφ).of_le (by norm_num)
    · exact Calc.contDiffOn_partialU hs.2.1 (cv φ cbφ)
    · exact (cu Ω cbΩ).of_le (by norm_num)
  · fin_cases i
    · exact hrb.lower.mono hCB
    · exact low hrb true
    · exact low hrb false
    · exact jrUU
    · exact jrUV
    · exact low hφ true
    · exact low hφ false
    · exact jpUV
    · exact low hΩ true

end CriticalCollapse.BnChainD
