module

public import CriticalCollapse.Proofs.CovRootB.Background
public import CriticalCollapse.Model.HawkingMass
public import CriticalCollapse.Proofs.CovRootB.Kappa
public import CriticalCollapse.Proofs.CovRootB.CutoffAssembly
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.B0.Mono
public import CriticalCollapse.Model.IsDoubleNullSolution
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set Elem B0

/-- BRANCH-NEGATIVE L.158 and BN-CONTINUITY L.39: the backward region
between its centre curve and its fixed outgoing cutoff, in the regular
(u,xi) chart. The centre function is the actual chart label of Gamma_eps. -/
def backwardRegion (u ue top : ℝ) (centre : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | u ≤ p.1 ∧ p.1 ≤ ue ∧ centre p.1 ≤ p.2 ∧ p.2 ≤ top}

section Background
variable {n : ℕ} (hn : 4 ≤ n) {Λ kappa CE uIn V0 : ℝ}
    {O r phi Ominus rminus phiminus : ℝ × ℝ → ℝ}
    (hkappa : 0 < kappa) (hCE : 0 < CE)
    (hsmall : |uIn| ≤ min (1 / 2) ((kappa / (4 * CE)) ^ (1 / (2 - b0alpha n))))
    (hB0IN51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) O r phi ∧
      EqOn O Ominus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn phi phiminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        CE⁻¹ * |Real.log (-p.1)| ≤ |phi p| ∧ |phi p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) phi p| ∧
        |partialU (regionExt uIn V0) phi p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] phi) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) phi))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - kappa / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ O p ∧ O p ≤ CE * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) O p| ≤ CE * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (O q))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (O q))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))

include hn hkappa hCE hsmall hB0IN51 in
/-- Graph node COV-CUTm (COVERING L.283–298). BN-05 is taken with its
complete (a),(b),(c) source conclusion on the single backward solution,
including the prescribed data, all regular-centre clauses, positivity and
the epsilon-uniform initial-cone lower bound in both charts. BN-05e retains
both scalar convergence through order two and the radius difference.
The Remark 6.1 input retains all four C1 estimates on the whole C0 segment.
Only their required clauses are projected inside the proof. -/
theorem covCutm_fullSource_of_inputs
    {u Vsharp Vflat eta Cd Cc epsStar ep kappa1 : ℝ}
    (centre : ℝ → ℝ → ℝ) (Oe re scalar : ℝ → ℝ × ℝ → ℝ)
    (dataO dataR dataScalar : ℝ → ℝ × ℝ → ℝ) (a0 : ℝ → ℝ)
    (paperRadius : ℝ → ℝ × ℝ → ℝ) (paperDomain : ℝ → Set (ℝ × ℝ))
    (phiZero : ℝ → ℝ)
    (hu : u ∈ Ico uIn 0) (hep : ep ∈ Ioo 0 epsStar)
    (huep : u ≤ Elem.uEps ep) (hcentre : centre ep u ≤ 0)
    (hsharp : 0 < Vsharp) (hflat : Vflat = Vsharp / 2) (hwidth : Vsharp ≤ V0)
    (hrIn : 0 < r (u, Vflat)) (hCd : 0 < Cd) (hCc : 0 < Cc)
    (heps2 : ep ≤ kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd))
    (heps3 : ep ≤ kappa * Vflat * |u| ^ eta / (8 * Cc))
    (hBN05 : ∃ c0 > 0, ∀ e ∈ Ioo 0 epsStar,
      let De := backwardRegion u (Elem.uEps e) Vsharp (centre e)
      IsDoubleNullSolution 3 Λ De (Oe e) (re e) (scalar e) ∧
      (∀ p ∈ De ∩ {p | p.1 = Elem.uEps e},
        Oe e p = dataO e p ∧ re e p = dataR e p ∧ scalar e p = dataScalar e p) ∧
      (∀ p ∈ De ∩ {p | p.2 = centre e p.1},
        re e p = 0 ∧ Oe e p = 1 ∧ partialV De (re e) p = 1 / 2 ∧
        hawkingMass Λ De (Oe e) (re e) p = 0 ∧ scalar e p = (1 - e) * a0 p.1) ∧
      (∀ p ∈ De, 0 < partialV De (re e) p) ∧
      (∀ p ∈ De, p.2 ≠ centre e p.1 → 0 < re e p) ∧
      (∀ V ∈ Icc (centre e u) Vsharp,
        c0 ≤ derivWithin (fun W => re e (u, W)) (Icc (centre e u) Vsharp) V) ∧
      ∀ p ∈ paperDomain e ∩ {p | p.1 = u},
        c0 * kappa1 ≤ partialV (paperDomain e) (paperRadius e) p)
    (hBN05e :
      (∃ C > 0, ∀ e ∈ Ioo 0 epsStar, ∀ i ≤ 2,
        ∀ rho ∈ Icc 0 (re e (u, Vsharp)),
          |iteratedDerivWithin i
            (fun rho => scalar e (u,
              Function.invFunOn (fun W => re e (u, W)) (Icc (centre e u) Vsharp) rho))
            (Icc 0 (re e (u, Vsharp))) rho -
            iteratedDerivWithin i phiZero (Icc 0 (r (u, V0))) rho| ≤ C * e) ∧
      ∀ e ∈ Ioo 0 epsStar, ∀ V ∈ Icc 0 Vsharp,
        |re e (u, V) - r (u, V)| ≤ Cd * e * |u| ^ (b0c n ^ 2 + 2 - 2 * eta))
    (hP_rDoubleNullDifferenceOnC0 : ∀ e ∈ Ioo 0 epsStar,
      let De := backwardRegion u (Elem.uEps e) Vsharp (centre e)
      ∀ t ∈ Icc u (Elem.uEps e),
        |re e (t, 0) - r (t, 0)| ≤ Cc * e * |t| ^ (b0c n ^ 2 + 2 - eta) ∧
        |partialV De (re e) (t, 0) - partialV (regionExt uIn V0) r (t, 0)| ≤
          Cc * e * |t| ^ (b0c n ^ 2 + 2 - eta) ∧
        |partialV De (scalar e) (t, 0) -
          (1 - e) * partialV (regionExt uIn V0) phi (t, 0)| ≤
          Cc * e * |t| ^ (b0c n ^ 2 + 1 - eta) ∧
        |partialV De (fun p => Oe e p / partialV De (re e) p) (t, 0) -
          partialV (regionExt uIn V0)
            (fun p => O p / partialV (regionExt uIn V0) r p) (t, 0)| ≤
          Cc * e * |t| ^ (b0c n ^ 2 - 1 - eta)) :
    let a := centre ep u
    let reSlice := fun V => re ep (u, V)
    let scalarSlice := fun V => scalar ep (u, V)
    let mu := (kappa / 16) * Vsharp * |u| ^ (b0c n ^ 2 + 2)
    (u, Vsharp) ∈ backwardRegion u (Elem.uEps ep) Vsharp (centre ep) ∧
    (∀ V ∈ Icc 0 Vsharp,
      |reSlice V - r (u, V)| ≤ Cd * ep * |u| ^ (b0c n ^ 2 + 2 - 2 * eta)) ∧
    0 < mu ∧ 2 * mu ≤ r (u, Vsharp) - r (u, Vflat) ∧
    r (u, Vflat) + mu ≤ reSlice Vsharp ∧ 2 * mu ≤ r (u, V0) - r (u, Vflat) ∧
    2 * reSlice 0 < 2 * r (u, Vflat) ∧
    ContDiffOn ℝ 4 reSlice (Icc a Vsharp) ∧ StrictMonoOn reSlice (Icc a Vsharp) ∧
    BijOn reSlice (Icc a Vsharp) (Icc 0 (reSlice Vsharp)) ∧
    Icc 0 (r (u, Vflat) + mu) ⊆ Icc 0 (reSlice Vsharp) ∧
    ContDiffOn ℝ 4 (Function.invFunOn reSlice (Icc a Vsharp)) (Icc 0 (reSlice Vsharp)) ∧
    ContDiffOn ℝ 3 (fun rho => scalarSlice (Function.invFunOn reSlice (Icc a Vsharp) rho))
      (Icc 0 (r (u, Vflat))) ∧
    r (u, Vflat) ∈ interior (Icc 0 (reSlice Vsharp)) := by
  dsimp only
  obtain ⟨c0, hc0, hB⟩ := hBN05
  obtain ⟨hsol, _, hnormal, _, _, hpositive, _⟩ := hB ep hep
  have hmaps : MapsTo (fun V : ℝ => (u, V)) (Icc (centre ep u) Vsharp)
      (backwardRegion u (Elem.uEps ep) Vsharp (centre ep)) := by
    intro V hV
    exact ⟨le_rfl, huep, hV⟩
  have hpath : ContDiffOn ℝ 4 (fun V : ℝ => ((u, V) : ℝ × ℝ))
      (Icc (centre ep u) Vsharp) := by fun_prop
  have hregR : ContDiffOn ℝ 4 (fun V => re ep (u, V)) (Icc (centre ep u) Vsharp) :=
    hsol.2.2.2.1.comp hpath hmaps
  have hregPhi : ContDiffOn ℝ 3 (fun V => scalar ep (u, V)) (Icc (centre ep u) Vsharp) :=
    hsol.2.2.2.2.1.comp (hpath.of_le (by norm_num)) hmaps
  have ha : centre ep u < Vsharp := hcentre.trans_lt hsharp
  have hcenterPoint := hnormal (u, centre ep u)
    ⟨⟨le_rfl, huep, le_rfl, ha.le⟩, rfl⟩
  have hgap : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ V0 →
      kappa / 4 * (b - a) * |u| ^ (b0c n ^ 2 + 2) ≤ r (u, b) - r (u, a) ∧
      r (u, b) - r (u, a) ≤ kappa * (b - a) * |u| ^ (b0c n ^ 2 + 2) := by
    intro a b ha hab hb
    exact covBackground_gap_of_inputs hn hkappa hCE hsmall hB0IN51 a b ha hab hb u hu
  obtain ⟨hmu, hgapSharp, hmargin, hroom, hW⟩ :=
    covCutm_margins_of_inputs (re := fun V => re ep (u, V))
      hu.2 hkappa hsharp hflat hwidth hCd hCc hep.1.le
      heps2 heps3 hgap (hBN05e.2 ep hep Vsharp ⟨hsharp.le, le_rfl⟩)
      ((hP_rDoubleNullDifferenceOnC0 ep hep u ⟨le_rfl, huep⟩).1)
  have hparam := covCutm_parametrization_of_inputs ha hrIn hmu
    ⟨hregR, hregPhi, fun V hV => hc0.trans_le (hpositive V hV)⟩ hcenterPoint.1 hmargin
  exact ⟨⟨le_rfl, huep, ha.le, le_rfl⟩, hBN05e.2 ep hep,
    hmu, hgapSharp, hmargin, hroom, hW, hparam⟩

end Background
end CriticalCollapse.CovRootB
