module

public import CriticalCollapse.Proofs.B03265.CornerClosedEstimate
public import CriticalCollapse.Proofs.B03265.CornerAprioriWidth

@[expose] public section
namespace CriticalCollapse.B03265
open Set

/-- Graph node BNC09-03, data-uniform analytic estimate. Constants are chosen before every rectangle and solution;
the outer width and the uniqueness cutoff are independently respected.
The source E1/E2 jet bounds and the corner size are explicit inputs.
This is the analytic intermediate for the source-family root. -/
theorem bnc0903_uniform_rectangle_bounds (Λ B K : ℝ)
    (hΛ : Λ < 0) (hB : 0 ≤ B) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ η0 ηu : ℝ, 0 < η0 → 0 < ηu →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ η0 ∧ δ ≤ ηu ∧
      ∀ c x y : ℝ, 0 < x → 0 < y → x+y ≤ δ →
      ∀    {Ω2 r φ : ℝ × ℝ → ℝ}
    (_hX : IsDoubleNullSolution 2 Λ (cornerNullRectangle c x y) Ω2 r φ)
    (_hr0 : r (c,c)=0)
    (_hU0 : partialU (cornerNullRectangle c x y) r (c,c)=-(1/2:ℝ))
    (_hV0 : partialV (cornerNullRectangle c x y) r (c,c)=(1/2:ℝ))
    (_hφ0 : |φ (c,c)| ≤ B) (_hω0 : |Real.log (Ω2 (c,c))| ≤ B)
    (_hE1 : ∀ u ∈ Icc (c-x) c,
      |partialU (cornerNullRectangle c x y) φ (u,c)| ≤ B ∧
      |partialU (cornerNullRectangle c x y) (partialU (cornerNullRectangle c x y) φ) (u,c)| ≤ B ∧
      |partialU (cornerNullRectangle c x y) (partialV (cornerNullRectangle c x y) φ) (u,c)| ≤ B ∧
      |partialU (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q)) (u,c)| ≤ B ∧
      |partialU (cornerNullRectangle c x y)
        (partialU (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q))) (u,c)| ≤ B)
    (_hE2 : ∀ v ∈ Icc c (c+y),
      |partialV (cornerNullRectangle c x y) φ (c,v)| ≤ B ∧
      |partialV (cornerNullRectangle c x y) (partialV (cornerNullRectangle c x y) φ) (c,v)| ≤ B ∧
      |partialV (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q)) (c,v)| ≤ B ∧
      |partialV (cornerNullRectangle c x y)
        (partialV (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q))) (c,v)| ≤ B)

    (_h0 : cornerJetProfile (cornerNullRectangle c x y) r (fun q => Real.log (Ω2 q)) φ (c,c) ≤ K) ,
    Inv.fieldCkNorm 2 (cornerNullRectangle c x y) φ+
      Inv.fieldCkNorm 2 (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q))+
      Inv.fieldCkNorm 3 (cornerNullRectangle c x y) r ≤ C ∧
    (∀ p ∈ cornerNullRectangle c x y,
      (1/4:ℝ) ≤ -partialU (cornerNullRectangle c x y) r p ∧
      -partialU (cornerNullRectangle c x y) r p ≤ 1 ∧
      (1/4:ℝ) ≤ partialV (cornerNullRectangle c x y) r p ∧
      partialV (cornerNullRectangle c x y) r p ≤ 1) ∧
    (∀ p ∈ cornerNullRectangle c x y, (p.2-p.1)/4 ≤ r p) ∧
    (∀ p ∈ cornerNullRectangle c x y, C⁻¹ ≤ Ω2 p ∧ Ω2 p ≤ C) := by
  let O := Real.exp (B+1)
  let F := 9*B
  let H := B+1+F^2+|Λ| * O/2
  let T := 17*(B+8*H*F)
  let J := 2*F*T+|Λ|/2*O*(B+1)
  let P := (B+2)*H+F^2+2*F*T
  let Q := |Λ|/2*O*(B+2)
  let C0 := (B+F+T)+H+(1+H+P+Q)+O
  have hO : 0 < O := Real.exp_pos _
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hC0 : 0 < C0 := by dsimp only [C0]; positivity
  let C := C0+K+1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC0C : C0 ≤ C := by dsimp only [C]; linarith only [hK]
  have hKC : K ≤ C := by dsimp only [C]; linarith only [hC0]
  refine ⟨C,hC,?_⟩
  intro η0 ηu hη0 hηu
  obtain ⟨δ,hδ,hδ0,hδu,hwidth⟩ := bnc0903_uniform_apriori_width Λ B C η0 ηu hB hC.le hη0 hηu
  refine ⟨δ,hδ,hδ0,hδu,?_⟩
  intro c x y hx hy hs Ω2 r φ hX hr0 hU0 hV0 hφ0 hω0 hE1 hE2 h0
  have hw := hwidth (x+y) ⟨by linarith only [hx,hy],hs⟩ (4*C) ⟨by positivity,le_rfl⟩
  have hh := bnc0903_rectangle_closed_estimate hΛ hx hy hB hC hw.1 hw.2.1
    hX hr0 hU0 hV0 hφ0 hω0 hE1 hE2 (h0.trans hKC) hC0C hw.2.2.1 hw.2.2.2
  refine ⟨hh.1.trans hC0C,hh.2.1,hh.2.2.1,?_⟩
  intro p hp
  exact ⟨(inv_anti₀ hC0 hC0C).trans (hh.2.2.2 p hp).1,
    (hh.2.2.2 p hp).2.trans hC0C⟩

end CriticalCollapse.B03265
