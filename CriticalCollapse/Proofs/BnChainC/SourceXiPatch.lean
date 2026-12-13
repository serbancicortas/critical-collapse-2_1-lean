module

public import CriticalCollapse.Proofs.BnChainC.NearRowPatch
public import CriticalCollapse.Proofs.BnChainC.RadiusXiClosure
public import CriticalCollapse.Proofs.BnChainC.LapseXiClosure
public import CriticalCollapse.Proofs.BnChainB.ActualPolygon

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set Bnc181 GGGou2

/-- Graph nodes BNC-08 and BN-05f: patch the scalar and log-lapse source rows
from outside the centre neighbourhood with its top jets. Derive
all radius rows from Ray v and wave r and all squared-lapse rows
from its logarithm. In particular no higher radius or squared-lapse
row in the centre neighbourhood is a premise. These are explicit
analytic inputs, not fragments named as full graph predecessors. -/
theorem bn05f_xi_rows_from_source
    {Λ a δ C A : ℝ} {J : Set ℝ} {c X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hleft : ∀ ε ∈ J, a < c ε) (hwidth : ∀ ε ∈ J, c ε+δ ≤ X ε)
    (hs : ∀ ε ∈ J, IsDoubleNullSolution 3 Λ (bnc04Domain a (c ε) (X ε)) (Ω ε) (r ε) (φ ε))
    (hΩ : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), |Ω ε p| ≤ C)
    (hfirst : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q))],
        |f p| ≤ C ∧ |partialU (bnc04Domain a (c ε) (X ε)) f p| ≤ C ∧
        |partialV (bnc04Domain a (c ε) (X ε)) f p| ≤ C)
    (haway : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), δ/2 ≤ p.2-p.1 →
      ∀ f ∈ [φ ε,(fun q => Real.log (Ω ε q))],
        ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
          |((partialU (bnc04Domain a (c ε) (X ε)))^[i]
            ((partialV (bnc04Domain a (c ε) (X ε)))^[j] f)) p| ≤ C)
    (hnear : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), p.2-p.1 ≤ δ →
      ∀ w : List Bool, w.length=3 →
        |wordPartial (bnc04Domain a (c ε) (X ε)) w (φ ε) p| ≤ A ∧
        |wordPartial (bnc04Domain a (c ε) (X ε)) w (fun q => Real.log (Ω ε q)) p| ≤ A) :
    ∃ K > 0, ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
          |((partialU (bnc04Domain a (c ε) (X ε)))^[i]
            ((partialV (bnc04Domain a (c ε) (X ε)))^[j] f)) p| ≤ K := by
  have hright (ε : ℝ) (hε : ε ∈ J) : c ε < X ε := by linarith [hwidth ε hε]
  have hD (ε : ℝ) (hε : ε ∈ J) := (hs ε hε).2.1
  have hcl (ε : ℝ) (hε : ε ∈ J) :=
    (BnChainB.bncdU1_polygon_geometry (hleft ε hε) (hright ε hε)).1
  let N := max C (max A (2*C/(δ/2)+A*(δ/2)))
  have hCN : C ≤ N := le_max_left _ _
  have hN : 0 ≤ N := hC.trans hCN
  have phiRows := bn05f_patch_xi_rows hδ hA hD hcl
    (fun ε hε => (hs ε hε).2.2.2.2.1) hwidth
    (fun ε hε p hp => hfirst ε hε p hp (φ ε) (by simp))
    (fun ε hε p hp hoff => haway ε hε p hp hoff (φ ε) (by simp))
    (fun ε hε p hp hn w hw => (hnear ε hε p hp hn w hw).1)
  have logRows := bn05f_patch_xi_rows hδ hA hD hcl
    (fun ε hε => (hs ε hε).2.2.1.log (fun p hp => ((hs ε hε).2.2.2.2.2.1 p hp).ne')) hwidth
    (fun ε hε p hp => hfirst ε hε p hp (fun q => Real.log (Ω ε q)) (by simp))
    (fun ε hε p hp hoff => haway ε hε p hp hoff (fun q => Real.log (Ω ε q)) (by simp))
    (fun ε hε p hp hn w hw => (hnear ε hε p hp hn w hw).2)
  obtain ⟨R,hR,radius⟩ := bn05f_radius_xi_closure Λ C N hC hN
  obtain ⟨O,hO,lapse⟩ := bn05f_lapse_xi_closure C N hC hN
  let K := 1+N+R+O
  have hNK : N ≤ K := by dsimp [K]; linarith
  have hRK : R ≤ K := by dsimp [K]; linarith
  have hOK : O ≤ K := by dsimp [K]; linarith
  refine ⟨K,by dsimp [K]; linarith,?_⟩
  intro ε hε p hp f hf i hi j hij
  have hr := hfirst ε hε p hp (r ε) (by simp)
  have hp' := hfirst ε hε p hp (φ ε) (by simp)
  have hw := hfirst ε hε p hp (fun q => Real.log (Ω ε q)) (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with hf | hf | hf | hf <;> subst f
  · exact (radius _ _ _ _ (hs ε hε) (hcl ε hε) p hp hr.1 (hΩ ε hε p hp)
      hr.2.1 hr.2.2 hp'.2.2 hw.2.2
      (phiRows ε hε p hp 0 (by omega) 2 (by omega))
      (logRows ε hε p hp 0 (by omega) 2 (by omega)) i hi j hij).trans hRK
  · exact (phiRows ε hε p hp i hi j hij).trans hNK
  · exact (logRows ε hε p hp i hi j hij).trans hNK
  · exact (lapse _ _ (hD ε hε) (hs ε hε).2.2.1 (hs ε hε).2.2.2.2.2.1
      p hp (hΩ ε hε p hp) (logRows ε hε p hp) i hi j hij).trans hOK

end CriticalCollapse.BnChainC
