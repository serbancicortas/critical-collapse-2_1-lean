module

public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set DoubleNull

/-- STRIP2-G/J source realization. Equal classical fields
on a common subdomain have equal outgoing jets computed in their original
ambient domains, through every available order. Boundary jets use unique
within-domain derivatives; no equality of extensions is required. -/
theorem strip2G_ambientOutgoingJets {P Q R : Set (ℝ × ℝ)}
    {f g : ℝ × ℝ → ℝ} {n k : ℕ}
    (hRP : R ⊆ P) (hRQ : R ⊆ Q)
    (hP : UniqueDiffOn ℝ P) (hQ : UniqueDiffOn ℝ Q) (hR : UniqueDiffOn ℝ R)
    (hf : ContDiffOn ℝ n f P) (hg : ContDiffOn ℝ n g Q)
    (hfg : EqOn f g R) (hk : k ≤ n) :
    EqOn ((partialV P)^[k] f) ((partialV Q)^[k] g) R := by
  induction k generalizing n f g with
  | zero => exact hfg
  | succ k ih =>
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have hf' : ContDiffOn ℝ m (partialV P f) P :=
      contDiffOn_partialV (n := (m : ℕ∞)) (by simpa using hf) hP
    have hg' : ContDiffOn ℝ m (partialV Q g) Q :=
      contDiffOn_partialV (n := (m : ℕ∞)) (by simpa using hg) hQ
    have hfg' : EqOn (partialV P f) (partialV Q g) R := by
      intro p hp
      calc
        partialV P f p = partialV R f p :=
          (Model2.partialV_subset hRP hR hp
            (hf.differentiableOn (by norm_num) p (hRP hp))).symm
        _ = partialV R g p := partialV_congr hfg hp
        _ = partialV Q g p := Model2.partialV_subset hRQ hR hp
          (hg.differentiableOn (by norm_num) p (hRQ hp))
    simpa only [Function.iterate_succ_apply] using ih hf' hg' hfg' (by omega)

/-- STRIP2-G source realization. Agreement on a common
domain identifies the incoming first derivative in the two ambient
solutions, including boundary points of the common domain. -/
theorem strip2G_ambientIncomingJet {P Q R : Set (ℝ × ℝ)}
    {f g : ℝ × ℝ → ℝ}
    (hRP : R ⊆ P) (hRQ : R ⊆ Q) (hR : UniqueDiffOn ℝ R)
    (hf : DifferentiableOn ℝ f P) (hg : DifferentiableOn ℝ g Q)
    (hfg : EqOn f g R) : EqOn (partialU P f) (partialU Q g) R := by
  intro p hp
  calc
    partialU P f p = partialU R f p :=
      (Model2.partialU_subset hRP hR hp (hf p (hRP hp))).symm
    _ = partialU R g p := partialU_congr hfg hp
    _ = partialU Q g p := Model2.partialU_subset hRQ hR hp (hg p (hRQ hp))

end CriticalCollapse.RrChainD
