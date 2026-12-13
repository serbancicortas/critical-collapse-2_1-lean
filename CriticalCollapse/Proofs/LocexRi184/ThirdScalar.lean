module

public import CriticalCollapse.Proofs.LocexRi184.Jets
public import CriticalCollapse.Proofs.LocexRi184.Directional

@[expose] public section

namespace CriticalCollapse.LocexRi184

open Set DoubleNull

/-- Graph node RIA-JET (RI-GAPS-A L115–129): differentiating the undivided scalar
wave equation along an outgoing segment twice uses only C³. The last third derivative
is multiplied by the vanishing radius; the zero-factor rule avoids a fourth derivative. -/
theorem riaJet_transverseThird (C : J0c.RegularCentre)
    (hr3 : ContDiffOn ℝ 3 C.radius C.D) (hφ3 : ContDiffOn ℝ 3 C.scalar C.D)
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    partialV C.D (partialV C.D (partialV C.D C.scalar)) (s,s) =
      5 * partialU C.D (partialV C.D (partialV C.D C.scalar)) (s,s) := by
  let I := Icc s (s + C.h)
  have hmap : ∀ t ∈ I, (s,t) ∈ C.D := by
    intro t ht
    have hh := C.segment s hs (t-s) (by constructor <;> linarith [ht.1, ht.2])
    simpa only [add_sub_cancel] using hh
  have hp := C.diagonal hs
  have his : s ∈ I := ⟨le_rfl, by linarith [C.hh]⟩
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith [C.hh])
  have rU : ContDiffOn ℝ 2 (partialU C.D C.radius) C.D := contDiffOn_partialU (n := 2) hr3 C.unique
  have rV : ContDiffOn ℝ 2 (partialV C.D C.radius) C.D := contDiffOn_partialV (n := 2) hr3 C.unique
  have φU : ContDiffOn ℝ 2 (partialU C.D C.scalar) C.D := contDiffOn_partialU (n := 2) hφ3 C.unique
  have φV : ContDiffOn ℝ 2 (partialV C.D C.scalar) C.D := contDiffOn_partialV (n := 2) hφ3 C.unique
  have φUV : ContDiffOn ℝ 1 (partialU C.D (partialV C.D C.scalar)) C.D :=
    contDiffOn_partialU (n := 1) φV C.unique
  have rVU : ContDiffOn ℝ 1 (partialV C.D (partialU C.D C.radius)) C.D :=
    contDiffOn_partialV (n := 1) rU C.unique
  have rVV : ContDiffOn ℝ 1 (partialV C.D (partialV C.D C.radius)) C.D :=
    contDiffOn_partialV (n := 1) rV C.unique
  have φVU : ContDiffOn ℝ 1 (partialV C.D (partialU C.D C.scalar)) C.D :=
    contDiffOn_partialV (n := 1) φU C.unique
  have φVV : ContDiffOn ℝ 1 (partialV C.D (partialV C.D C.scalar)) C.D :=
    contDiffOn_partialV (n := 1) φV C.unique
  have dslice {f : ℝ × ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f C.D)
      (hn : n ≠ 0) {t : ℝ} (ht : t ∈ I) :
      HasDerivWithinAt (fun x => f (s,x)) (partialV C.D f (s,t)) I t :=
    LocPos.hasDerivWithinAt_sliceV ((hf (s,t) (hmap t ht)).differentiableWithinAt hn) hmap
  have hfirst : ∀ t ∈ I,
      2 * (partialV C.D C.radius (s,t) * partialU C.D (partialV C.D C.scalar) (s,t) +
        C.radius (s,t) * partialV C.D (partialU C.D (partialV C.D C.scalar)) (s,t)) =
      -(partialV C.D (partialU C.D C.radius) (s,t) * partialV C.D C.scalar (s,t) +
        partialU C.D C.radius (s,t) * partialV C.D (partialV C.D C.scalar) (s,t)) -
      (partialV C.D (partialV C.D C.radius) (s,t) * partialU C.D C.scalar (s,t) +
        partialV C.D C.radius (s,t) * partialV C.D (partialU C.D C.scalar) (s,t)) := by
    intro t ht
    have dl := ((dslice hr3 (by norm_num) ht).mul (dslice φUV one_ne_zero ht)).const_mul 2
    have dr := (((dslice rU (by norm_num) ht).mul (dslice φV (by norm_num) ht)).neg).sub
      ((dslice rV (by norm_num) ht).mul (dslice φU (by norm_num) ht))
    apply (hI t ht).eq_deriv _ _ dr
    exact dl.congr (fun x hx => by simpa only [Pi.mul_apply, Pi.neg_apply, Pi.sub_apply, mul_assoc] using
      (C.waveScalar (s,x) (hmap x hx)).symm)
      (by simpa only [Pi.mul_apply, Pi.neg_apply, Pi.sub_apply, mul_assoc] using (C.waveScalar (s,t) (hmap t ht)).symm)
  have dlast : HasDerivWithinAt
      (fun t => C.radius (s,t) * partialV C.D (partialU C.D (partialV C.D C.scalar)) (s,t))
      (partialV C.D C.radius (s,s) * partialV C.D (partialU C.D (partialV C.D C.scalar)) (s,s)) I s := by
    apply J0c.hasDerivWithinAt_mul_zero (dslice hr3 (by norm_num) his) (C.radiusZero s hs)
    have hc : ContinuousOn (partialV C.D (partialU C.D (partialV C.D C.scalar))) C.D :=
      (contDiffOn_partialV (n := 0) φUV C.unique).continuousOn
    exact (hc (s,s) hp).comp (by fun_prop) hmap
  have dl := (((dslice rV (by norm_num) his).mul (dslice φUV one_ne_zero his)).add dlast).const_mul 2
  have dr := (((dslice rVU one_ne_zero his).mul (dslice φV (by norm_num) his)).add
    ((dslice rU (by norm_num) his).mul (dslice φVV one_ne_zero his))).neg.sub
    (((dslice rVV one_ne_zero his).mul (dslice φU (by norm_num) his)).add
      ((dslice rV (by norm_num) his).mul (dslice φVU one_ne_zero his)))
  have he := (hI s his).eq_deriv _ (dl.congr (fun t ht => by simpa only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply,
      Pi.sub_apply] using (hfirst t ht).symm)
    (by simpa only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply] using
      (hfirst s his).symm)) dr
  have hrc := partialU_partialV_comm C.radiusC2 C.unique hp (C.closureInterior hs)
  obtain ⟨hrm, hrvv, _⟩ := J0c.rr63Dc2J0_radiusSecond C hs
  have hrvc : partialV C.D (partialU C.D C.radius) (s,s) = 0 := hrc.symm.trans hrm
  have hdrvv := J0c.hasDerivWithinAt_diagonal
    ((rVV _ hp).differentiableWithinAt one_ne_zero) (fun t ht => C.diagonal ht)
  have hzrvv : HasDerivWithinAt (fun t => partialV C.D (partialV C.D C.radius) (t,t))
      0 (Icc C.a C.b) s := (hasDerivWithinAt_const s (Icc C.a C.b) 0).congr
    (fun t ht => (J0c.rr63Dc2J0_radiusSecond C ht).2.1)
    (J0c.rr63Dc2J0_radiusSecond C hs).2.1
  have hsum := (uniqueDiffOn_Icc C.hab s hs).eq_deriv _ hdrvv hzrvv
  obtain ⟨_, _, hrr, _⟩ := third_commutations C.unique hr3 hp (C.closureInterior hs)
  obtain ⟨hφc, _, hφcc, _⟩ := third_commutations C.unique hφ3 hp (C.closureInterior hs)
  have hφfirst := J0c.rr63Dc2J0_scalarFirst C hs
  rw [C.radiusV s hs, J0c.rr63Dc2J0_radiusU C hs] at he
  simp only [hrvv, hrvc, hrr, hφc, hφcc, hφfirst] at he
  have hcancel := congrArg (fun x : ℝ => x * partialV C.D C.scalar (s,s)) hsum
  nlinarith [hcancel]

/-- Graph node RIA-JET (RI-GAPS-A L115–129): the four universal third scalar jets.
Together with commutation these determine every ordered third null derivative. -/
theorem riaJet_scalarThird (C : J0c.RegularCentre)
    (hr3 : ContDiffOn ℝ 3 C.radius C.D) (hφ3 : ContDiffOn ℝ 3 C.scalar C.D)
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    let g₃ := derivWithin (derivWithin (derivWithin C.trace (Icc C.a C.b))
      (Icc C.a C.b)) (Icc C.a C.b) s
    partialU C.D (partialU C.D (partialU C.D C.scalar)) (s,s) = 5 * g₃ / 16 ∧
    partialU C.D (partialU C.D (partialV C.D C.scalar)) (s,s) = g₃ / 16 ∧
    partialU C.D (partialV C.D (partialV C.D C.scalar)) (s,s) = g₃ / 16 ∧
    partialV C.D (partialV C.D (partialV C.D C.scalar)) (s,s) = 5 * g₃ / 16 := by
  dsimp only
  have hp := C.diagonal hs
  have φU : ContDiffOn ℝ 2 (partialU C.D C.scalar) C.D := contDiffOn_partialU (n := 2) hφ3 C.unique
  have φV : ContDiffOn ℝ 2 (partialV C.D C.scalar) C.D := contDiffOn_partialV (n := 2) hφ3 C.unique
  have φUU := contDiffOn_partialU (n := 1) φU C.unique
  have φUV := contDiffOn_partialU (n := 1) φV C.unique
  have φVV := contDiffOn_partialV (n := 1) φV C.unique
  have duu := J0c.hasDerivWithinAt_diagonal ((φUU _ hp).differentiableWithinAt one_ne_zero)
    (fun t ht => C.diagonal ht)
  have duv := J0c.hasDerivWithinAt_diagonal ((φUV _ hp).differentiableWithinAt one_ne_zero)
    (fun t ht => C.diagonal ht)
  have dvv := J0c.hasDerivWithinAt_diagonal ((φVV _ hp).differentiableWithinAt one_ne_zero)
    (fun t ht => C.diagonal ht)
  have heVV := (uniqueDiffOn_Icc C.hab s hs).eq_deriv _ dvv
    ((duv.const_mul 3).congr (fun t ht => (J0c.rr63Dc2J0_scalarRatios C ht).1)
      (J0c.rr63Dc2J0_scalarRatios C hs).1)
  have heUU := (uniqueDiffOn_Icc C.hab s hs).eq_deriv _ duu
    ((duv.const_mul 3).congr (fun t ht => (J0c.rr63Dc2J0_scalarRatios C ht).2)
      (J0c.rr63Dc2J0_scalarRatios C hs).2)
  have hg : ∀ t ∈ Icc C.a C.b,
      derivWithin (derivWithin C.trace (Icc C.a C.b)) (Icc C.a C.b) t =
        8 * partialU C.D (partialV C.D C.scalar) (t,t) := by
    intro t ht
    have hh := (J0c.rr63Dc2J0_scalarSecondJet C ht).1
    linarith
  have dg := (duv.const_mul 8).congr hg (hg s hs)
  have heg := dg.derivWithin (uniqueDiffOn_Icc C.hab s hs)
  obtain ⟨hc, _, _, hcu⟩ := third_commutations C.unique hφ3 hp (C.closureInterior hs)
  rw [hc] at heVV heUU heg
  rw [hcu] at heUU
  have ht := riaJet_transverseThird C hr3 hφ3 hs
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Graph node RIA-JET (RI-GAPS-A L128–129): the third scalar centre jet in the
source (t,rho) directions, with within-domain derivatives throughout. -/
theorem riaJet_scalarThirdRhoT (C : J0c.RegularCentre)
    (hr3 : ContDiffOn ℝ 3 C.radius C.D) (hφ3 : ContDiffOn ℝ 3 C.scalar C.D)
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    let g₃ := derivWithin (derivWithin (derivWithin C.trace (Icc C.a C.b))
      (Icc C.a C.b)) (Icc C.a C.b) s
    partialRho C.D (partialRho C.D (partialRho C.D C.scalar)) (s,s) = 0 ∧
    partialT C.D (partialT C.D (partialT C.D C.scalar)) (s,s) = g₃ ∧
    partialT C.D (partialT C.D (partialRho C.D C.scalar)) (s,s) = 0 ∧
    partialT C.D (partialRho C.D (partialRho C.D C.scalar)) (s,s) = g₃ / 2 := by
  dsimp only
  have hp := C.diagonal hs
  obtain ⟨hA, hB, hC, hE⟩ := riaJet_scalarThird C hr3 hφ3 hs
  obtain ⟨hc, hdu, hcc, hcu⟩ := third_commutations C.unique hφ3 hp (C.closureInterior hs)
  have he := directional_third C.unique hφ3 hp
  rw [hc, hdu, hcc, hcu, hA, hB, hC, hE] at he
  obtain ⟨hr, ht, httr, htrr⟩ := he
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end CriticalCollapse.LocexRi184
