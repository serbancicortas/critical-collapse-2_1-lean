module

public import CriticalCollapse.Proofs.Remainder.ScalarJetMap

@[expose] public section
namespace CriticalCollapse.Remainder

/-- EXT-D2, EXTE-CLOSE §5.1: the commuted scalar coefficient
has scale 1/x and its source has scale t²/x. The extra background
second scalar jet scales as t² and is shared by both solutions. -/
theorem scalarTransportJetMap_scaling {x t : ℝ} (hx : x ≠ 0) (ht : t ≠ 0)
    (z : Fin 8 → ℝ) :
    let s : Fin 8 → ℝ := ![x,1,x*t,t,x*t^2,t,t^2,1/x]
    scalarTransportJetMap (fun i => s i*z i) 0 = scalarTransportJetMap z 0/x ∧
    scalarTransportJetMap (fun i => s i*z i) 1 = (t^2/x)*scalarTransportJetMap z 1 := by
  intro s
  constructor <;> dsimp [scalarTransportJetMap,s] <;> field_simp [hx,ht]

/-- EXT-D2, EXTE-CLOSE §5.1: the complete physical commuted
source has weight w*t²/x. In the application t=x^beta and
w=epsilon*x^-eta. There is no second-scalar difference assumption. -/
theorem scalar_commuted_source_scaled {C M : ℝ} (hC : 0 < C) (hM : 0 ≤ M) :
    ∃ K > 0, ∀ x t : ℝ, 0 < x → 0 < t →
      ∀ z zE : Fin 8 → ℝ,
      (∀ i, |z i| ≤ C) → (∀ i, |zE i| ≤ C) → C⁻¹ ≤ z 0 → C⁻¹ ≤ zE 0 →
      ∀ ε w : ℝ, ε ∈ Set.Icc (0:ℝ) 1 → ε ≤ w →
      (∀ i, |zE i-z i| ≤ M*w) →
      let s : Fin 8 → ℝ := ![x,1,x*t,t,x*t^2,t,t^2,1/x]
      let y := fun i => s i*z i
      let yE := fun i => s i*zE i
      |scalarTransportJetMap yE 1-(1-ε)*scalarTransportJetMap y 1-
        (1-ε)*(scalarTransportJetMap yE 0-scalarTransportJetMap y 0)*y 6| ≤ K*w*t^2/x := by
  obtain ⟨K,hK,H⟩ := scalar_commuted_source_bound hC hM
  refine ⟨K,hK,?_⟩
  intro x t hx ht z zE hz hzE hz0 hzE0 ε w hε hεw hdiff s y yE
  have hs := scalarTransportJetMap_scaling hx.ne' ht.ne' z
  have hsE := scalarTransportJetMap_scaling hx.ne' ht.ne' zE
  have heq : scalarTransportJetMap yE 1-(1-ε)*scalarTransportJetMap y 1-
      (1-ε)*(scalarTransportJetMap yE 0-scalarTransportJetMap y 0)*y 6 =
      (t^2/x)*(scalarTransportJetMap zE 1-(1-ε)*scalarTransportJetMap z 1-
        (1-ε)*(scalarTransportJetMap zE 0-scalarTransportJetMap z 0)*z 6) := by
    dsimp only [y,yE]
    rw [hs.1,hs.2,hsE.1,hsE.2]
    dsimp [s]
    ring
  rw [heq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^2/x)]
  exact (mul_le_mul_of_nonneg_left (H z zE hz hzE hz0 hzE0 ε w hε hεw hdiff)
    (by positivity : 0 ≤ t^2/x)).trans_eq (by ring)

end CriticalCollapse.Remainder
