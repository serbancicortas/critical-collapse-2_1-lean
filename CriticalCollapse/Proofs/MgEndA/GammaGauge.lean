module

public import CriticalCollapse.Proofs.MgEndA.Centre
public import CriticalCollapse.Proofs.MgEndA.RadiusBase
public import CriticalCollapse.Proofs.MgEndA.RayModel
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology B0 DoubleNull Elem CextO

section
variable {n : ℕ} {Λ κ uIn V0 ε : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
variable
    (hB0Sol :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0Extpos : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))

include hn hΛ huIn hV0 hB0Sol hB0Extpos


/-- Graph node MG-APP-MASS#gamma-asymptotics,
physical/model bridge: for the actual unperturbed cone datum, its model
gamma equals the physical quotient Omega squared / partialV r in the V
chart. Both sides satisfy B2 with centre value two, derived from the full
SOL conclusion; no identification is added as a hypothesis. -/
theorem mgAppMass_backgroundGamma_of_inputs (hε : 0 < ε)
    (hu : uEps ε ∈ Ico uIn 0) :
    ∀ V ∈ forwardConeInterval n V0 ε,
      Elem.dataGamma (forwardRadius r V0 ε)
        (fun x => φ (uEps ε,forwardAreaInverse n r V0 ε x)) (r (uEps ε,V)) =
      Ω2 (uEps ε,V) / partialV (b0P n uIn V0) r (uEps ε,V) := by
  let I := forwardConeInterval n V0 ε
  let a := b0VGamma n (uEps ε)
  let R := forwardRadius r V0 ε
  let d := fun x => φ (uEps ε,forwardAreaInverse n r V0 ε x)
  let f := fun V => r (uEps ε,V)
  let p := fun V => φ (uEps ε,V)
  let g := fun V => Ω2 (uEps ε,V) / partialV (b0P n uIn V0) r (uEps ε,V)
  let G := fun V => 2 * Elem.dataOmega2 R d (f V)
  have hrad := mgAppData_radiusV_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos hε hu
  have hR : 0 < R := hrad.2.2.2.2.1
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (Mga268.mgApp_cone_endpoints hε hV0)
  have hmap : MapsTo (fun V : ℝ => (uEps ε,V)) I (b0P n uIn V0) :=
    fun V hV => ⟨hu.1,hu.2,hV.1,hV.2⟩
  have hp : ContDiffOn ℝ 3 p I := hB0Sol.1.2.2.2.2.1.comp
    (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hInvmap : MapsTo (forwardAreaInverse n r V0 ε) (Icc 0 R) I := by
    rw [← hrad.2.2.2.2.2.1]
    exact (surjOn_image f I).mapsTo_invFunOn
  have hd : ContDiffOn ℝ 3 d (Icc 0 R) :=
    hp.comp (hrad.2.2.2.2.2.2.1.of_le (by norm_num)) hInvmap
  have hf : ContDiffOn ℝ 4 f I := hrad.2.1
  have hfm : MapsTo f I (Icc 0 R) := by
    intro V hV
    rw [← hrad.2.2.2.2.2.1]
    exact ⟨V,hV,rfl⟩
  have hdf : ∀ V ∈ I, derivWithin f I V = partialV (b0P n uIn V0) r (uEps ε,V) :=
    fun V hV => (hrad.2.2.1 V hV).1
  have hdp : ∀ V ∈ I, derivWithin p I V = partialV (b0P n uIn V0) φ (uEps ε,V) := by
    intro V hV
    exact (B0.hasDerivWithinAt_vslice
      (hB0Sol.1.2.2.2.2.1.differentiableOn (by norm_num) _ (hmap hV)) hmap).derivWithin (hI V hV)
  have hdfpos : ∀ V ∈ I, 0 < derivWithin f I V := fun V hV => (hrad.2.2.1 V hV).2
  have hpos : ∀ V ∈ I, 0 < partialV (b0P n uIn V0) r (uEps ε,V) := by
    intro V hV
    rw [← hdf V hV]
    exact hdfpos V hV
  have htrace : ∀ V ∈ I, d (f V) = p V := by
    intro V hV
    change φ (uEps ε,forwardAreaInverse n r V0 ε (r (uEps ε,V))) = _
    rw [hrad.2.2.2.2.2.2.2.1 V hV]
  have hchain : ∀ V ∈ I,
      derivWithin d (Icc 0 R) (f V) * derivWithin f I V = derivWithin p I V := by
    intro V hV
    have hh := ((hd.differentiableOn (by norm_num) _ (hfm hV)).hasDerivWithinAt.comp V
      (hf.differentiableOn (by norm_num) V hV).hasDerivWithinAt hfm)
    exact ((hh.congr (fun y hy => (htrace y hy).symm) (htrace V hV).symm).derivWithin (hI V hV)).symm
  have hmodel := Mgapp295.mgAppData_modelLapse hR hd
  have hGder : ∀ V ∈ I, HasDerivWithinAt (fun W => Real.log (G W))
      (r (uEps ε,V) * (partialV (b0P n uIn V0) φ (uEps ε,V))^2 /
        partialV (b0P n uIn V0) r (uEps ε,V)) I V := by
    intro V hV
    have hh := (hmodel.2.2 (f V) (hfm hV)).comp V
      (hf.differentiableOn (by norm_num) V hV).hasDerivWithinAt hfm
    have hEq : ∀ W ∈ I, Real.log (G W) = Real.log 2 + Real.log (Elem.dataOmega2 R d (f W)) :=
      fun W _ => Real.log_mul (by norm_num) (Elem.dataOmega2_pos _ _ _).ne'
    have hh' := ((hasDerivWithinAt_const V I (Real.log 2)).add hh).congr
      (fun W hW => hEq W hW) (hEq V hV)
    convert hh' using 1
    rw [← hdf V hV,← hdp V hV,← hchain V hV]
    dsimp only [f]
    field_simp [(hdfpos V hV).ne']
    ring
  have hgder : ∀ V ∈ I, HasDerivWithinAt (fun W => Real.log (g W))
      (r (uEps ε,V) * (partialV (b0P n uIn V0) φ (uEps ε,V))^2 /
        partialV (b0P n uIn V0) r (uEps ε,V)) I V :=
    fun V hV => GammaCe.solution_logGamma_derivative hB0Sol.1 hmap hpos hV
  have hgpos : ∀ V ∈ I, 0 < g V := fun V hV =>
    div_pos (hB0Sol.1.2.2.2.2.2.1 _ (hmap hV)) (hpos V hV)
  have hGpos : ∀ V ∈ I, 0 < G V := fun _ _ => mul_pos (by norm_num) (Elem.dataOmega2_pos _ _ _)
  have hbase : g a = G a := by
    have hh := (mgAppData_centreNormalization_of_inputs hn hV0 hB0Sol _ hu).2
    change g a = 2 at hh
    rw [hh]
    change 2 = 2 * Elem.dataOmega2 R d (r (uEps ε,a))
    rw [hrad.2.2.2.1]
    simp [Elem.dataOmega2]
  have heq := mgAppData_rayUnique hgpos hGpos hgder hGder hbase
  exact fun V hV => (heq hV).symm

end
end CriticalCollapse.MgEndA
