module

public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Elem NCData

/-- Source RR-64-B §3.1 and RR-O2 §7.1: the first strip in (u,v),
cut off by v=v_epsilon at the corner of the separating curve. -/
noncomputable def firstStrip (uIn c Λ eps : ℝ) : Set (ℝ × ℝ) :=
  regionIIEps uIn (uEps eps) c Λ eps ∩ {p | p.2 ≤ vCurveEps c Λ eps (uEps eps)}

/-- Graph node RR-64-C2w (RR64D-CLOSE §2.2, RR-O2 §7.1–7.2):
the two globally valid weak estimates follow from the full O2-C2w output
on every bootstrap subdomain, by taking the entire first strip. The A4
derivative is in the common V chart, and its loss multiplies both weights.
The minimum keeps both versions of the source A4w-prime bound. This gives
no matched-chart A4 or independent contraction of the weak bootstrap. -/
theorem rr64c2w_of_inputs {n : ℕ} {c Λ theta : ℝ}
    {Ω r : ℝ × ℝ → ℝ} {ΩE rE : ℝ → ℝ × ℝ → ℝ}
    (hO2C2w : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsO > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps < epsO → eps < eps1 uIn →
      ∀ S : Set (ℝ × ℝ), S ⊆ firstStrip uIn c Λ eps →
        firstStrip uIn c Λ eps ∩ curveEps uIn (uEps eps) c Λ eps ⊆ S →
      ∀ p ∈ S,
        |(ΩE eps p / partialV (firstStrip uIn c Λ eps) (rE eps) p)⁻¹ -
          (Ω p / partialV (firstStrip uIn c Λ eps) r p)⁻¹| ≤
          C * theta⁻¹ * eps * |p.1|^(-theta) * (|p.2/p.1|^(c^2) + |p.1|^2) ∧
        |2*(n : ℝ)*|p.2|^(c^2) *
          (partialV (firstStrip uIn c Λ eps) (rE eps) p -
            partialV (firstStrip uIn c Λ eps) r p)| ≤
          C * theta⁻¹ * eps * (|p.1|^(c^2+2) + |p.2|^(c^2)) *
            min (|p.2|^(-theta))
              ((min |p.1| (|p.2|^(c^2/(c^2+2))))^(-theta*(c^2+2)/c^2))) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsO > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps < epsO → eps < eps1 uIn →
      ∀ p ∈ firstStrip uIn c Λ eps,
        |(ΩE eps p / partialV (firstStrip uIn c Λ eps) (rE eps) p)⁻¹ -
          (Ω p / partialV (firstStrip uIn c Λ eps) r p)⁻¹| ≤
          C * theta⁻¹ * eps * |p.1|^(-theta) * (|p.2/p.1|^(c^2) + |p.1|^2) ∧
        |2*(n : ℝ)*|p.2|^(c^2) *
          (partialV (firstStrip uIn c Λ eps) (rE eps) p -
            partialV (firstStrip uIn c Λ eps) r p)| ≤
          C * theta⁻¹ * eps * (|p.1|^(c^2+2) + |p.2|^(c^2)) *
            min (|p.2|^(-theta))
              ((min |p.1| (|p.2|^(c^2/(c^2+2))))^(-theta*(c^2+2)/c^2)) := by
  obtain ⟨U0, hU0, hU1, epsO, hepsO, C, hC, hweak⟩ := hO2C2w
  refine ⟨U0, hU0, hU1, epsO, hepsO, C, hC, ?_⟩
  intro uIn hu0 hu1 eps he0 he1 he2
  exact hweak uIn hu0 hu1 eps he0 he1 he2 (firstStrip uIn c Λ eps)
    Subset.rfl inter_subset_left

end CriticalCollapse.RrChainE
