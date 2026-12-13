module

public import CriticalCollapse.Proofs.B05274.ActualSources
public import CriticalCollapse.Proofs.GtCore148.HigherWords

@[expose] public section
namespace CriticalCollapse.B05274
open Set Bnc04b Bnc04c Bnc04d Bnc04e GGGou2

/-- Graph node BNC09-05: the actual scalar third jet
has the quantitative bound obtained from the source forcing and resolvent.
The bound is independent of the qualitative compactness size of that jet. -/
theorem bnc0905_scalar_transport_bound {c η θ θ0 B E : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ}
    (g : CornerGeometry c η r ((1-θ)/2) ((1+θ)/2))
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant c η)) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hR : ∀ p ∈ bncQuadrant c η, ∀ w : List Bool, w.length ≤ 3 →
      |wordPartial (bncQuadrant c η) w r p| ≤ B)
    (hF : ∀ p ∈ bncQuadrant c η, ∀ w : List Bool, w.length ≤ 2 →
      |wordPartial (bncQuadrant c η) w φ p| ≤ B)
    (hOut : ∀ u ∈ Icc (c-η) c, ∀ w : List Bool, w.length ≤ 3 →
      |wordPartial (bncQuadrant c η) w φ (u,c)| ≤ E)
    (hIn : ∀ v ∈ Icc c (c+η),
      |partialV (bncQuadrant c η) (partialV (bncQuadrant c η)
        (partialV (bncQuadrant c η) φ)) (c,v)| ≤ E)
    (hWave : ∀ p ∈ bncPuncturedQuadrant c η,
      2*r p*partialU (bncQuadrant c η) (partialV (bncQuadrant c η) φ) p +
      partialU (bncQuadrant c η) r p*partialV (bncQuadrant c η) φ p +
      partialV (bncQuadrant c η) r p*partialU (bncQuadrant c η) φ p = 0)
    (h0 : 0 ≤ θ) (hθ : θ ≤ θ0) (hθ0 : θ0 < 1/2)
    (hsmall : (0.40:ℝ)*((1+θ0)/(1-θ0))^4 ≤ 1/2) :
    let C := (4+17*cornerScale θ+20*(cornerScale θ)^2+50*(cornerScale θ)^3)*
      (E+(((1+θ)/2)/((1-θ)/2))*(1/((1-θ)/2))*(8*B^2))
    ‖actualBorelJet hη hφ‖ ≤ C := by
  apply (bnc0905_actual_jet_resolvent_bound hη g hφ hWave h0 hθ hθ0 hsmall).trans
  exact mul_le_mul_of_nonneg_left (bnc0905_actual_forcing_bound hη g hφ hB hE hR hF hOut hIn)
    (by unfold cornerScale; positivity)

/-- Graph node BNC09-05: a Borel-carrier bound
on the actual third jet controls all four canonical third derivatives on
the entire closed quadrant, including the corner. -/
theorem bnc0905_scalar_closed_bound {c η C E : ℝ} (hη : 0 < η)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (bncQuadrant c η))
    (hC : ‖actualBorelJet hη hφ‖ ≤ C) (hE : E ≤ C)
    (hOut : ∀ u ∈ Icc (c-η) c, ∀ w : List Bool, w.length ≤ 3 →
      |wordPartial (bncQuadrant c η) w φ (u,c)| ≤ E) :
    ∀ p ∈ bncQuadrant c η,
      |partialU (bncQuadrant c η) (partialU (bncQuadrant c η)
        (partialU (bncQuadrant c η) φ)) p| ≤ C ∧
      |partialU (bncQuadrant c η) (partialU (bncQuadrant c η)
        (partialV (bncQuadrant c η) φ)) p| ≤ C ∧
      |partialU (bncQuadrant c η) (partialV (bncQuadrant c η)
        (partialV (bncQuadrant c η) φ)) p| ≤ C ∧
      |partialV (bncQuadrant c η) (partialV (bncQuadrant c η)
        (partialV (bncQuadrant c η) φ)) p| ≤ C := by
  intro p hp
  by_cases he : p=(c,c)
  · subst p
    have hc : c ∈ Icc (c-η) c := ⟨by linarith,le_rfl⟩
    exact ⟨(hOut c hc [true,true,true] (by decide)).trans hE,
      (hOut c hc [true,true,false] (by decide)).trans hE,
      (hOut c hc [true,false,false] (by decide)).trans hE,
      (hOut c hc [false,false,false] (by decide)).trans hE⟩
  · let z : bncPuncturedQuadrant c η := ⟨p,hp,he⟩
    have hb (f : QuadrantBorel c η) (hf : ‖f‖ ≤ C) : |f z| ≤ C :=
      (bnc0904_borel_eval_bound f z).trans hf
    have h2 := hb (actualBorelJet hη hφ).1.1
      ((norm_fst_le _).trans ((norm_fst_le _).trans hC))
    have h3 := hb (actualBorelJet hη hφ).1.2
      ((norm_snd_le _).trans ((norm_fst_le _).trans hC))
    have h1 := hb (actualBorelJet hη hφ).2.1
      ((norm_fst_le _).trans ((norm_snd_le _).trans hC))
    have h0 := hb (actualBorelJet hη hφ).2.2
      ((norm_snd_le _).trans ((norm_snd_le _).trans hC))
    have h2' : |partialU (bncQuadrant c η) (partialV (bncQuadrant c η)
        (partialV (bncQuadrant c η) φ)) p| ≤ C := by
      rw [← bnc0904_actualJet_canonical hη hφ hp]
      exact h2
    exact ⟨h0,h1,h2',h3⟩

end CriticalCollapse.B05274
