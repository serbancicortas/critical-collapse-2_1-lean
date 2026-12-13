module

public import CriticalCollapse.Proofs.Bnc181.Corner
public import CriticalCollapse.Proofs.B03265.CornerRadiusClass

@[expose] public section
namespace CriticalCollapse.B03265
open Set AxcGeo2 AxcK3Verified Bnc181

/-- Graph node BNC09-03, order-one transport identities for the actual
double-null solution ( Part B L.217-232).
The chart uses `x = c-u`, `y = v-c`; all derivatives are within their
closed domains, including the two axes. -/
theorem bnc0903_actual_transport
    {Λ c η : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hη : 0 < η)
    (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hmap : MapsTo (cornerChart c) (quadrant η) D)
    (hr0 : r (c,c) = 0)
    (hA : 0 < partialV D r (c,c)) (hB : partialU D r (c,c) < 0)
    (hrpos : ∀ z ∈ quadrant η, z ≠ (0,0) → 0 < r (cornerChart c z)) :
    let ρ := r ∘ cornerChart c
    let ϕ := φ ∘ cornerChart c
    let P := scalarP η ϕ
    let Q := scalarQ η ϕ
    AxcGeo2.IsTransportField η P ∧ AxcGeo2.IsTransportField η Q ∧
    (∀ x ∈ Icc 0 η, ∀ y ∈ Icc 0 η, (x,y) ≠ (0,0) →
      Real.sqrt (ρ (x,y))*P (x,y) =
        Real.sqrt (ρ (x,0))*P (x,0) +
          ∫ t in (0:ℝ)..y, radiusB η ρ (x,t)*Q (x,t) /
            (2*Real.sqrt (ρ (x,t)))) ∧
    (∀ x ∈ Icc 0 η, ∀ y ∈ Icc 0 η, (x,y) ≠ (0,0) →
      Real.sqrt (ρ (x,y))*Q (x,y) =
        Real.sqrt (ρ (0,y))*Q (0,y) +
          ∫ t in (0:ℝ)..x, radiusA η ρ (t,y)*P (t,y) /
            (2*Real.sqrt (ρ (t,y)))) := by
  obtain ⟨Y,hr,hω,hφ⟩ := corner_c1Class hΛ hη hX hmap hr0 hA hB hrpos
  have hIF := (gtAxcIfForm Y).1
  dsimp only
  rw [← hr, ← hφ]
  exact ⟨hIF.p_field,hIF.q_field,hIF.transport_p,hIF.transport_q⟩

/-- Graph node BNC09-03, order-one transport identities ( Part B L.260-261): divide the exact weighted identities
by the positive radius. The right-hand operators are the actual Lemma K
transport operators, including the source edge terms. -/
theorem bnc0903_transport_operator_rows {η Λ : ℝ}
    {r ω φ : ℝ × ℝ → ℝ} (hIF : IsIFSolution η Λ r ω φ)
    (z : Punctured η) :
    scalarP η φ z.1 =
      Real.sqrt (r (z.1.1,0))*scalarP η φ (z.1.1,0) /
        Real.sqrt (r z.1) +
      transportP η r (scalarQ η φ) z ∧
    scalarQ η φ z.1 =
      Real.sqrt (r (0,z.1.2))*scalarQ η φ (0,z.1.2) /
        Real.sqrt (r z.1) +
      transportQ η r (scalarP η φ) z := by
  rcases z with ⟨⟨x,y⟩,⟨hx,hy⟩,hz⟩
  have hr : Real.sqrt (r (x,y)) ≠ 0 :=
    (Real.sqrt_pos.mpr (hIF.radius_pos (x,y) ⟨hx,hy⟩ hz)).ne'
  have hp := hIF.transport_p x hx y hy hz
  have hq := hIF.transport_q x hx y hy hz
  constructor
  · change scalarP η φ (x,y) = _ + _
    unfold transportP
    rw [← add_div]
    apply (eq_div_iff hr).2
    linarith
  · change scalarQ η φ (x,y) = _ + _
    unfold transportQ
    rw [← add_div]
    apply (eq_div_iff hr).2
    linarith

/-- Graph node BNC09-03, actual order-one operator rows: for a frozen double-null solution the pulled-back scalar
derivatives satisfy the Lemma K equations on the punctured quadrant. -/
theorem bnc0903_actual_operator_rows
    {Λ c η : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hη : 0 < η)
    (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hmap : MapsTo (cornerChart c) (quadrant η) D)
    (hr0 : r (c,c) = 0)
    (hA : 0 < partialV D r (c,c)) (hB : partialU D r (c,c) < 0)
    (hrpos : ∀ z ∈ quadrant η, z ≠ (0,0) → 0 < r (cornerChart c z)) :
    let ρ := r ∘ cornerChart c
    let ϕ := φ ∘ cornerChart c
    let P := scalarP η ϕ
    let Q := scalarQ η ϕ
    IsSourceTransportField η P ∧ IsSourceTransportField η Q ∧
      ∀ z : Punctured η,
        P z.1 = Real.sqrt (ρ (z.1.1,0))*P (z.1.1,0) /
            Real.sqrt (ρ z.1) + transportP η ρ Q z ∧
        Q z.1 = Real.sqrt (ρ (0,z.1.2))*Q (0,z.1.2) /
            Real.sqrt (ρ z.1) + transportQ η ρ P z := by
  obtain ⟨Y,hr,hω,hφ⟩ := corner_c1Class hΛ hη hX hmap hr0 hA hB hrpos
  have hIF := (gtAxcIfForm Y).1
  dsimp only
  rw [← hr, ← hφ]
  refine ⟨hIF.p_field,hIF.q_field,?_⟩
  intro z
  exact bnc0903_transport_operator_rows hIF z

/-- Graph node BNC09-03, corrected order-one loop on the actual scalar
solution ( BNC09-03 NOTE): once its radius
has the source slope window, the two-step term in its transport equation
is bounded by `0.684` times the scalar first-derivative supremum. -/
theorem bnc0903_actual_scalar_loop
    {Λ c η : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hη : 0 < η)
    (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hmap : MapsTo (cornerChart c) (quadrant η) D)
    (hr0 : r (c,c) = 0)
    (hA : 0 < partialV D r (c,c)) (hB : partialU D r (c,c) < 0)
    (hrpos : ∀ z ∈ quadrant η, z ≠ (0,0) → 0 < r (cornerChart c z))
    (R : Radius η (1/2) (1/2) (27/1000)) (hr : R.r = r ∘ cornerChart c) :
    let P := scalarP η (φ ∘ cornerChart c)
    puncturedSup η (twoStep η (r ∘ cornerChart c) P) ≤
      (684/1000:ℝ)*fieldSup η P := by
  have hp := (bnc0903_actual_operator_rows hΛ hη hX hmap hr0 hA hB hrpos).1
  rw [← hr]
  exact bnc0903_actual_orderOne_twoStep R hp

end CriticalCollapse.B03265
