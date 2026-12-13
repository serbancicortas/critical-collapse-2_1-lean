module

public import CriticalCollapse.Proofs.BnChainC.GaugeDevelopment
public import CriticalCollapse.Proofs.BnChainC.Family
public import CriticalCollapse.Proofs.BnChainB.CommonChartRadius

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Function DoubleNull BnChainA BnChainB CextO B0 B0ChainB B0x287 Elem Topology Geom

/-- BN-12. B0-MONO and B0-EXTPOS
give the strict order on the entire physical outgoing cone, including
pairs of points on opposite sides of the background interface. -/
theorem bn12_forward_cone_strictMono {n : ℕ} (hn : 4 ≤ n)
    {Λ a V0 ε : ℝ} {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (ha : a < 0) (hV0 : 0 < V0) (he : uEps ε ∈ Ico a 0)
    (hSol : IsDoubleNullSolution 3 Λ (b0P n a V0) Ωbg rbg φbg)
    (hLeft : ∀ p ∈ b0D a,
      1/2 ≤ partialV (b0D a) (fun q => rbg (toUV n q)) p)
    (hRight : ∀ p ∈ regionExt a V0, 0 < partialV (regionExt a V0) rbg p) :
    StrictMonoOn (fun V => rbg (uEps ε,V)) (forwardConeInterval n V0 ε) := by
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨_,hPaper,_⟩ := Prio9.bn06_backgroundChart hn ha hV0 hSol
  have hSlope (p : ℝ × ℝ) (hp : p ∈ b0P n a V0) :
      0 < partialV (b0P n a V0) rbg p := by
    by_cases hpneg : p.2 < 0
    · have hi : p ∈ toUV n '' b0D a := by
        rw [toUV_image_b0D hn₁]
        exact ⟨hp.1,hp.2.1,hp.2.2.1,hpneg⟩
      obtain ⟨q,hq,rfl⟩ := hi
      have hJac := (CovRootA.centreChartJacobian hn hq.2.2).1
      have hpos := (by norm_num : (0:ℝ) < 1/2).trans_le (hLeft q hq)
      rw [hPaper q hq] at hpos
      exact (div_pos_iff_of_pos_right hJac).mp hpos
    · have hExt : p ∈ regionExt a V0 := ⟨hp.1,hp.2.1,le_of_not_gt hpneg,hp.2.2.2⟩
      have hsub : regionExt a V0 ⊆ b0P n a V0 := fun q hq =>
        ⟨hq.1,hq.2.1,(b0Vchart_neg (n := n) hq.2.1).le.trans hq.2.2.1,hq.2.2.2⟩
      rw [← Model2.partialV_subset hsub (CovRootA.uniqueDiffOn_regionExt hV0) hExt
        (hSol.2.2.2.1.differentiableOn (by norm_num) p hp)]
      exact hRight p hExt
  change StrictMonoOn (fun V => rbg (uEps ε,V)) (Icc (b0VGamma n (uEps ε)) V0)
  have hline (V : ℝ) (hV : V ∈ Icc (b0VGamma n (uEps ε)) V0) :
      (uEps ε,V) ∈ b0P n a V0 := ⟨he.1,he.2,hV.1,hV.2⟩
  have hcont := hSol.2.2.2.1.continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) hline
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont
    (fun _ hV => (GammaCe.trace_hasDerivWithinAt hline
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hline _ (interior_subset hV)))).mono
        interior_subset)
    (fun _ hV => hSlope _ (hline _ (interior_subset hV)))

/-- BN-12. The inverse of the fixed
BNC-01 chart takes the entire retained outgoing interval into the
physical cone. It matches both the centre and the moving cutoff. -/
theorem bn12_common_cone_coordinates {n : ℕ} (hn : 4 ≤ n)
    {a vStar V0 ε Vcut : ℝ} (hae : a < uEps ε) (hvStar : vStar < 0)
    (hearly : uEps ε ≤ vStar) (hV0 : 0 < V0) (hc : Vcut ∈ Icc 0 V0) :
    let H := bnc01CommonCoordinate n vStar
    let x := invFunOn H (Icc (b0VGamma n a) V0)
    uEps ε < H Vcut ∧
    MapsTo x (Icc (uEps ε) (H Vcut)) (forwardConeInterval n V0 ε) ∧
    x (uEps ε) = b0VGamma n (uEps ε) ∧ x (H Vcut) = Vcut := by
  intro H x
  have hn₁ : 1 ≤ n := by omega
  have he0 := hearly.trans_lt hvStar
  have ha := hae.trans he0
  have hAB := (b0Vchart_neg (n := n) ha).trans hV0
  have hd := (bnc01_common_compact_charts hn₁ hvStar hAB).1
  have hcentre : b0VGamma n (uEps ε) ∈ Icc (b0VGamma n a) V0 := by
    exact ⟨(b0Vchart_le_iff hn₁ ha he0).mpr hae.le,
      (b0Vchart_neg he0).le.trans hV0.le⟩
  have hcut : Vcut ∈ Icc (b0VGamma n a) V0 :=
    ⟨(b0Vchart_neg ha).le.trans hc.1,hc.2⟩
  have hH : H (b0VGamma n (uEps ε)) = uEps ε :=
    bnc01_common_centre hn₁ hvStar hearly
  have hstart : x (uEps ε) = b0VGamma n (uEps ε) := by
    exact (congrArg x hH).symm.trans (hd.leftInvOn hcentre)
  have hb : uEps ε < H Vcut := by
    rw [← hH]
    exact hd.strictMonoOn hcentre hcut ((b0Vchart_neg he0).trans_le hc.1)
  have hsub : Icc (uEps ε) (H Vcut) ⊆ Icc (H (b0VGamma n a)) (H V0) :=
    Icc_subset_Icc (by rw [← hH]; exact (hd.mapsTo hcentre).1) (hd.mapsTo hcut).2
  refine ⟨hb,?_,hstart,hd.leftInvOn hcut⟩
  intro ξ hξ
  change x ξ ∈ Icc (b0VGamma n (uEps ε)) V0
  refine ⟨?_,(hd.mapsTo_inv (hsub hξ)).2⟩
  rw [← hstart]
  exact hd.symm.strictMonoOn.monotoneOn (hsub ⟨le_rfl,hb.le⟩) (hsub hξ) hξ.1

/-- Graph node BN-12. The full
backward and forward solution clauses in their source charts give
the closed-triangle development for the literal negative-family
assignment. The physical cut is the inverse of the chart in
BN-04, and the outgoing radius and scalar data are the Def. 6.1
traces in the common chart. BN-10 supplies the strict initial
radius margin at that cutoff. The centre normalization and positivity
supply the backward regular centre and all vertex inputs. -/
theorem bn12_family_in_canonical_cones_of_inputs
    {n : ℕ} (hn : 4 ≤ n) {Λ a V0 Vsharp εFam εStar εMG κ₁ : ℝ}
    {κ C C_I Cm : ℝ}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ} {vStar : ℝ → ℝ}
    {Dmax initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {I J : ℝ → Set ℝ} {χ : ℝ → ℝ → ℝ}
    {Ω r φ Ωd : ℝ → ℝ × ℝ → ℝ}
    (ha : a ∈ Ioo (-1 : ℝ) 0) (hV0 : 0 < V0)
    (hWidth : Vsharp ∈ Ioc (0 : ℝ) (κ₁*V0/2))
    (hWidthBg : Vsharp ≤ V0) (_hCm : 0 < Cm) (hεMG : εFam ≤ εMG)
    (hChart : ∀ ε ∈ Ioo 0 εFam, uEps ε ≤ vStar ε ∧ vStar ε < 0)
    (hBackground :
    (IsDoubleNullSolution 3 Λ (b0P n a V0) Ωbg rbg φbg ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ωbg) (b0D a) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D a) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D a)) ∧
      ∀ u ∈ Ico a 0,
        rbg (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n a V0) Ωbg rbg (u, b0VGamma n u) = 0 ∧
        φbg (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n a V0) rbg (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D a,
      partialV (b0D a) (fun q => rbg (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ωbg (u',p.2) * rbg (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D a) (fun q => rbg (toUV n q)) p ∧
      (p.2 - p.1) / 2 ≤ rbg (toUV n p)) ∧
    (∀ p ∈ regionExt a V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt a V0) rbg p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) ∧
    ((∀ p ∈ b0P n a V0 \ B0x287.gammaP n a, 0 < rbg p) ∧
      ∀ p ∈ regionExt a V0,
        rbg (p.1,0) ≤ rbg p ∧ |p.1| / 2 ≤ rbg (p.1,0) ∧ 0 < |p.1| / 2) ∧
    (∀ Vflat ∈ Ioc 0 V0,
      let rIn := gaugeF a rbg Vflat / 2
      let rBg := gaugeF a rbg V0 / 2
      (∀ ρ ∈ Icc 0 rIn, initialScalar n a V0 rbg φbg ρ =
        φbg (a,Function.invFunOn (gaugeF a rbg) (Icc (b0VGamma n a) V0) (2 * ρ))) ∧
      ContDiffOn ℝ 3 (initialScalar n a V0 rbg φbg) (Icc 0 rIn) ∧
      ContDiffOn ℝ 3 (initialScalar n a V0 rbg φbg) (Icc 0 rBg) ∧
      (Vflat < V0 → rIn < rBg) ∧
      derivWithin (initialScalar n a V0 rbg φbg) (Icc 0 rIn) 0 = b0c n / |a|) ∧
    (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' B0.regionII n Λ a
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ 2 - 1 / 2) *
          (|Λ| / (b0c n ^ 2 + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ 2) *
            |p.1| ^ (b0c n ^ 2 + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ωbg p / dV rbg p
      let logQ := fun p => Real.log (Ωbg p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ rbg p ∧ rbg p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ 2))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ 2))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV rbg p ∧
        dV rbg p ≤ C_I * (|p.1| ^ ((b0c n) ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ 2) ≤ Ωbg p ∧ Ωbg p ≤ C_I * |p.1| ^ ((b0c n) ^ 2) ∧
        -- `du φbg leading asymptotic`
        |dU φbg p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φbg II`
        |dV φbg p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ 2 + 1)) ∧
        |dU (dV φbg) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ 2)) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c n) ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 rbg II`
        |dV (dV rbg) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 3) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU rbg) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 φbg II`
        |Real.sqrt (rbg p) * dV (dV φbg) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ 2 + 5 / 2)) ∧
        |dU (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ 2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ 2) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of rbg II`
        |dU (dU (dV rbg)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ 2) ∧
        |dU (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ 2 + 1)) ∧
        -- `bound for dV3 rbg II`
        |dV (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 4) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φbg II`
        |Real.sqrt (rbg p) * dV (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ 2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 rbg II`
        |dV (dV (dV (dV rbg))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ 2 + 5) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) ∧
      (∀ p ∈ D,
        |rbg p+p.1/2| ≤ C_I*|p.1|^((b0c n)^2+2) ∧
        |dU rbg p+1/2| ≤ C_I*|p.1|^(2 : ℕ) ∧
        |dV rbg p-dVa p| ≤ C_I*|dVa p| *|p.1|^(2-b0alpha n)) ∧
      (let RI := B0.regionI n Λ a
       let thetaC := fun v =>
         let p := (uCurve (b0c n) Λ v,v)
         Real.sqrt (rbg (toUV n p))*partialV RI (φbg ∘ toUV n) p /
           partialV RI (rbg ∘ toUV n) p
       let phiC := fun u => φbg (u,b0VC n Λ u)
       let approx := phiA (b0c n) Λ thetaC phiC
       let psi := fun p : ℝ × ℝ => φbg p-approx (p.1,b0vOfV n p.2)
       (∀ p ∈ D,
         |approx (p.1,b0vOfV n p.2)+b0c n*Real.log (-p.1)-2*b0c n*Real.log 2| ≤
           C_I*|p.1|^(2-b0alpha n) ∧
         let E := regionIIRect n (b0c n) Λ a p.1 p.2
         (∫ W in b0VC n Λ p.1..p.2, (partialV E psi (p.1,W))^2)+
           (∫ u' in p.1..uC p.2, ∫ W in b0VC n Λ u'..p.2,
             |u'|⁻¹*(partialV E psi (u',W))^2) ≤
               |p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) ∧
       ∀ u ∈ Ico a 0, approx (u,Elem.b0vC n Λ u) = phiC u)) ∧
    (∀ p ∈ regionExt a V0,
        C⁻¹ * |Real.log (-p.1)| ≤ |φbg p| ∧ |φbg p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt a V0) φbg p| ∧
        |partialU (regionExt a V0) φbg p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V0))^[j] φbg) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V0))^[j - 1]
            (partialU (regionExt a V0) (partialV (regionExt a V0) φbg))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |rbg p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt a V0) rbg p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt a V0) rbg p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt a V0))^[i] rbg) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt a V0) rbg p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt a V0))^[i - 1]
            (partialU (regionExt a V0) (partialV (regionExt a V0) rbg))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ωbg p ∧ Ωbg p ≤ C * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt a V0) Ωbg p| ≤ C * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V0))^[j] (fun q => Real.log (Ωbg q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V0))^[j - 1]
            (partialU (regionExt a V0)
              (partialV (regionExt a V0) (fun q => Real.log (Ωbg q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))) ) :
    let Vflat := Vsharp/2
    let rIn := rbg (a,Vflat)
    let c₀ := κ/4
    let μ := (1/2)*c₀*(Vsharp-Vflat)*|a|^(b0c n^2+2)
    let ε₂ := μ/Cm
    let T := fun ε => bnTildeV n a V0 Ωbg rbg ε
    let Vcut := fun ε => invFunOn (T ε) (Icc 0 V0) Vsharp
    let H := fun ε => bnc01CommonCoordinate n (vStar ε)
    let X := fun ε => H ε (Vcut ε)
    let x := fun ε => invFunOn (H ε) (Icc (b0VGamma n a) V0)
    let B := fun ε => kM a (uEps ε) (X ε)
    let K := fun ε => paperChartDomain (I ε) (J ε) (χ ε) (B ε)
    let F := fun ε => domainOfDependence (forwardRadius rbg V0 ε)
    let d := forwardDatum n rbg φbg V0
    let family := negativeFamily (fun ε ξ => φ ε (a,ξ))
      (fun ε => invFunOn (fun ξ => r ε (a,ξ)) (Icc a (X ε)))
      (initialScalar n a V0 rbg φbg)
    (hCutoff : εFam ≤ min (min (eps1 a) ε₂) εStar) →
    (hBn10 : ∃ k₂ > 0,
      (∀ ε ∈ Ioo (0 : ℝ) εStar, ∀ V ∈ Icc 0 V0,
        derivWithin (T ε) (Icc 0 V0) V ∈ Icc κ₁ k₂) ∧
      TendstoUniformlyOn (fun ε V => derivWithin (T ε) (Icc 0 V0) V)
        (fun _ => (4 : ℝ)^(-(b0c n^2+2))) (𝓝[>] 0) (Icc 0 V0) ∧
      (∀ ε ∈ Ioo (0 : ℝ) εStar, ε ≤ ε₂ → rIn+μ ≤ r ε (a,X ε)) ∧
      (c₀*(V0-Vflat)*|a|^(b0c n^2+2) ≤ rbg (a,V0)-rIn ∧
        0 < c₀*(V0-Vflat)*|a|^(b0c n^2+2)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) (min (min (eps1 a) ε₂) εStar),
        let R := fun ξ => r ε (a,ξ)
        let source := Icc a (X ε)
        let range := Icc 0 (r ε (a,X ε))
        let ξ := invFunOn R source
        ContDiffOn ℝ 4 R source ∧ StrictMonoOn R source ∧ BijOn R source range ∧
        Icc 0 (rIn+μ) ⊆ range ∧ ContDiffOn ℝ 4 ξ range ∧
        InvOn ξ R source range ∧ MapsTo ξ (Icc 0 rIn) source ∧
        EqOn (coneDatum a a (X ε) (r ε) (φ ε)) (fun ρ => φ ε (a,ξ ρ)) (Icc 0 rIn))) →
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      B ε ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (B ε) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (K ε)
        (paperChartLapse (J ε) (χ ε) (Ω ε))
        (paperChartField (χ ε) (r ε)) (paperChartField (χ ε) (φ ε)) ∧
      (∀ ξ ∈ Icc (uEps ε) (X ε),
        Ω ε (uEps ε,ξ) = Ωd ε (uEps ε,ξ) ∧
        r ε (uEps ε,ξ) = rbg (uEps ε,x ε ξ) ∧
        φ ε (uEps ε,ξ) = (1-ε)*φbg (uEps ε,x ε ξ)) ∧
      (∀ p ∈ B ε ∩ centerLine,
        r ε p = 0 ∧ Ω ε p = 1 ∧ partialV (B ε) (r ε) p = 1/2 ∧
        hawkingMass Λ (B ε) (Ω ε) (r ε) p = 0 ∧ φ ε p = (1-ε)*(-b0c n * Real.log (-p.1))) ∧
      (∀ p ∈ B ε, 0 < partialV (B ε) (r ε) p) ∧
      (∀ p ∈ B ε, p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (B ε) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (K ε) (paperChartField (χ ε) (r ε)) p)) →
    (hBn04 : ∀ ε ∈ Ioo 0 εMG,
      ContDiffOn ℝ 3 (d ε) (Icc 0 (forwardRadius rbg V0 ε)) ∧
      ∃ ΩF rF φF : ℝ × ℝ → ℝ,
        IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε) (d ε) (F ε) ΩF rF φF ∧
        (∀ ρ ∈ Ioc (0 : ℝ) (forwardRadius rbg V0 ε),
          IsDevelopment 2 Λ ρ (d ε) (domainOfDependence ρ) ΩF rF φF) ∧
        ∀ Vret ∈ Ioc (0 : ℝ) (κ₁*V0/2),
          let Vretε := invFunOn (T ε) (Icc 0 V0) Vret
          let ρ₀ := rbg (uEps ε,Vretε)
          Vretε ∈ Ioo (0 : ℝ) V0 ∧ T ε Vretε = Vret ∧
          ρ₀ ∈ Ioo (0 : ℝ) (forwardRadius rbg V0 ε) ∧
          IsDevelopment 2 Λ ρ₀ (d ε) (domainOfDependence ρ₀) ΩF rF φF ∧
          ∀ (D : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
            IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε) (d ε) D Ω' r' φ' →
            D = F ε ∧ {p ∈ F ε | p.2 ≤ 2*ρ₀} ⊆ D) →
    (hC3Fwd : ∀ ε ∈ Ioo 0 εFam, ∀ ΩF rF φF : ℝ × ℝ → ℝ,
      IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε) (d ε) (F ε) ΩF rF φF →
      ContDiffOn ℝ 3 ΩF (F ε) ∧ ContDiffOn ℝ 4 rF (F ε) ∧ ContDiffOn ℝ 3 φF (F ε)) →
    ∀ ε ∈ Ioo 0 εFam, ∃ ΩS rS φS : ℝ × ℝ → ℝ,
      IsDevelopment 3 Λ rIn (family (-ε)) (domainOfDependence rIn) ΩS rS φS := by
  intro Vflat rIn c₀ μ ε₂ T Vcut H X x B K F d family hCutoff hBn10 hBn05 hBn04 hC3Fwd ε hε
  have he10 := hε.2.trans_le hCutoff
  have he₁ := he10.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have he₂ : ε ≤ ε₂ := he10.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have heB := (bn01_between_iff ha.2 ha.1 hε.1).mpr he₁
  have heStar : ε ∈ Ioo 0 εStar := ⟨hε.1,he10.trans_le (min_le_right _ _)⟩
  have hflat : (a,Vflat) ∈ regionExt a V0 :=
    ⟨le_rfl,ha.2,by dsimp [Vflat]; linarith [hWidth.1],
      by dsimp [Vflat]; linarith [hWidth.1]⟩
  obtain ⟨hReach,hVertex,hPositive⟩ := hBackground.2.2.2.1.2 _ hflat
  have hrIn : 0 < rIn := (hPositive.trans_le hVertex).trans_le hReach
  have hκ : 0 < κ := by
    have hp := (hBackground.2.2.1 _ hflat).2
    have hpow : 0 < |a|^(b0c n^2+2) := Real.rpow_pos_of_pos (abs_pos.mpr ha.2.ne) _
    exact (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mp
      ((mul_pos_iff_of_pos_right hpow).mp hp)
  have hμ : 0 < μ := by
    dsimp only [μ,c₀,Vflat]
    have hpow : 0 < |a|^(b0c n^2+2) := Real.rpow_pos_of_pos (abs_pos.mpr ha.2.ne) _
    exact mul_pos (mul_pos (by positivity) (by linarith [hWidth.1])) hpow
  obtain ⟨_,_,_,_,hMargin,_,_⟩ := hBn10
  have hstrict : rIn < r ε (a,X ε) := (lt_add_of_pos_right rIn hμ).trans_le
    (hMargin ε heStar he₂)
  have heMG : ε ∈ Ioo 0 εMG := ⟨hε.1,hε.2.trans_le hεMG⟩
  obtain ⟨_,ΩF,rF,φF,hF,_,hCuts⟩ := hBn04 ε heMG
  have hCut : Vcut ε ∈ Icc 0 V0 := Ioo_subset_Icc_self (hCuts Vsharp hWidth).1
  obtain ⟨hb,hχ,_,_⟩ := bn12_common_cone_coordinates hn heB.1 (hChart ε hε).2
    (hChart ε hε).1 hV0 hCut
  have hMono := bn12_forward_cone_strictMono hn ha.2 hV0 ⟨heB.1.le,heB.2⟩
    hBackground.1.1 (fun p hp => (hBackground.2.1 p hp).2.1)
    (fun p hp => (hBackground.2.2.1 p hp).2.trans_le (hBackground.2.2.1 p hp).1)
  obtain ⟨_,_,hBack⟩ := hBn05
  obtain ⟨_,hB,_,hTrace,hCentre,hPos,hRpos,_,_⟩ := hBack ε heStar
  have hRC : Gt36Q.Gluing.GluingRegularCentre Λ (B ε) (Ω ε) (r ε) := by
    refine ⟨fun t ht => (hCentre (t,t) ⟨ht,rfl⟩).1,?_,
      fun t ht => (hCentre (t,t) ⟨ht,rfl⟩).2.2.2.1⟩
    intro p hp hlt
    exact hRpos p hp (fun h => hlt.ne h)
  have haB : (a,a) ∈ B ε := ⟨le_rfl,heB.1.le,le_rfl,(heB.1.trans hb).le⟩
  have hv := hCentre (a,a) ⟨haB,rfl⟩
  have hmatch (ξ : ℝ) (hξ : ξ ∈ Icc (uEps ε) (X ε)) :
      r ε (uEps ε,ξ) = rbg (uEps ε,x ε ξ) ∧
      φ ε (uEps ε,ξ) = (1-ε)*φbg (uEps ε,x ε ξ) := (hTrace ξ hξ).2
  have hdev := bn12_development_of_source_cone hrIn heB.1 hb hstrict
    hB hRC hPos hv.2.1 hv.2.2.1 hF.1 (hC3Fwd ε hε ΩF rF φF hF) hχ hMono hmatch
  have hfamily : family (-ε) = coneDatum a a (X ε) (r ε) (φ ε) := by
    funext ρ
    simp only [family,negativeFamily,ite_eq_left (neg_neg_of_pos hε.1),neg_neg,coneDatum]
  rw [hfamily]
  exact hdev

end CriticalCollapse.BnChainC
