module

public import CriticalCollapse.Proofs.BnChainB.SecondSources

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set

/-- Graph node BNCD-TU, within-domain second product rule
(BNCD-CLOSE §3.6). Both factors need only two derivatives. -/
theorem bncdTU_second_product {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => f q*g q)) p =
      partialV D (partialV D f) p*g p+2*partialV D f p*partialV D g p+
        f p*partialV D (partialV D g) p := by
  have hfv := Calc.contDiffOn_partialV hD hf
  have hgv := Calc.contDiffOn_partialV hD hg
  have df := hf.differentiableOn (by norm_num) p hp
  have dg := hg.differentiableOn (by norm_num) p hp
  have dfv := hfv.differentiableOn (by norm_num) p hp
  have dgv := hgv.differentiableOn (by norm_num) p hp
  have he : EqOn (partialV D (fun q => f q*g q))
      (fun q => partialV D f q*g q+f q*partialV D g q) D :=
    fun q hq => DoubleNull.partialV_mul (hD q hq)
      (hf.differentiableOn (by norm_num) q hq) (hg.differentiableOn (by norm_num) q hq)
  rw [Calc.partialV_congr he hp,DoubleNull.partialV_add
    (f := fun q => partialV D f q*g q) (g := fun q => f q*partialV D g q)
    (hD p hp) (dfv.mul dg) (df.mul dgv),
    DoubleNull.partialV_mul (hD p hp) dfv dg,DoubleNull.partialV_mul (hD p hp) df dgv]
  ring

/-- Graph node BNCD-TU, second derivative of a sum
(BNCD-CLOSE §3.6), within the same closed source domain. -/
theorem bncdTU_second_add {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => f q+g q)) p =
      partialV D (partialV D f) p+partialV D (partialV D g) p := by
  have he : EqOn (partialV D (fun q => f q+g q))
      (fun q => partialV D f q+partialV D g q) D :=
    fun q hq => DoubleNull.partialV_add (hD q hq)
      (hf.differentiableOn (by norm_num) q hq) (hg.differentiableOn (by norm_num) q hq)
  rw [Calc.partialV_congr he hp]
  exact DoubleNull.partialV_add (hD p hp)
    ((Calc.contDiffOn_partialV hD hf).differentiableOn (by norm_num) p hp)
    ((Calc.contDiffOn_partialV hD hg).differentiableOn (by norm_num) p hp)

/-- Graph node BNCD-TU, second derivative of a constant multiple
(BNCD-CLOSE §3.6), with no change in source differentiability. -/
theorem bncdTU_second_const_mul {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (a : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => a*f q)) p = a*partialV D (partialV D f) p := by
  have hh := bncdTU_second_product hD
    (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => a) D) hf hp
  have hz : partialV D (fun _ : ℝ × ℝ => a) = fun _ => 0 := by
    funext q
    simp [partialV]
  rw [hz] at hh
  simpa [partialV] using hh

/-- Graph node BNCD-TU, actual third-jet transport sources
(BNCD-CLOSE §3.6). Twice differentiating the undivided scalar equation
keeps the highest jets linear. The only differentiations are of C2
sources built from the C3 solution; no fourth scalar/lapse jet occurs. -/
theorem bncdTU_second_source_identities {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D)) (hr : ∀ p ∈ D, r p ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let dV := partialV D
    let ell := fun q => Real.log (Ω q)
    let A := fun q => (Λ/2)*Ω q*r q
    let G := scalarWaveSource D r φ
    dV (dV A) p = (Λ/2)*Ω p*
      (r p*((dV ell p)^2+dV (dV ell) p)+2*dV r p*dV ell p+dV (dV r) p) ∧
    dV (dV G) p = -(dV A p*dV φ p+2*A p*dV (dV φ) p+
      partialU D r p*dV (dV (dV φ)) p+dV (dV (dV r)) p*partialU D φ p+
      4*dV (dV r) p*G p+5*dV r p*dV G p)/(2*r p) ∧
    dV (dV (fun q => -partialU D φ q*dV φ q+(Λ/2)*Ω q)) p =
      -dV G p*dV φ p-2*G p*dV (dV φ) p-partialU D φ p*dV (dV (dV φ)) p+
      (Λ/2)*Ω p*((dV ell p)^2+dV (dV ell) p) := by
  intro dV ell A G
  have hD := hs.2.1
  have hΩ : ContDiffOn ℝ 2 Ω D := hs.2.2.1.of_le (by norm_num)
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hφ3 := hs.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hφ3.of_le (by norm_num)
  have hur : ContDiffOn ℝ 2 (partialU D r) D := Calc.contDiffOn_partialU hD hr3
  have hvr : ContDiffOn ℝ 2 (dV r) D := Calc.contDiffOn_partialV hD hr3
  have hup : ContDiffOn ℝ 2 (partialU D φ) D := Calc.contDiffOn_partialU hD hφ3
  have hvp : ContDiffOn ℝ 2 (dV φ) D := Calc.contDiffOn_partialV hD hφ3
  have hG : ContDiffOn ℝ 2 G D := ((hur.mul hvp).add (hvr.mul hup)).neg.div
    (contDiffOn_const.mul hr2) (fun q hq => mul_ne_zero (by norm_num) (hr q hq))
  have hUR : EqOn (dV (partialU D r)) A D := by
    intro q hq
    change partialV D (partialU D r) q = A q
    rw [Calc.partialV_partialU_comm hD hcl hr2 hq]
    exact (bncdALG_first_identities hs hq (hr q hq)).1
  have hUP : EqOn (dV (partialU D φ)) G D := by
    intro q hq
    change partialV D (partialU D φ) q = G q
    rw [Calc.partialV_partialU_comm hD hcl hφ2 hq]
    exact (bncdALG_first_identities hs hq (hr q hq)).2.1
  have hUR2 := Calc.partialV_congr hUR hp
  have hUP2 := Calc.partialV_congr hUP hp
  dsimp only [dV] at hUR hUP hUR2 hUP2
  have hΩ1 := (bncdALG_lapse_derivative hD (hΩ.of_le (by norm_num)) hp
    (hs.2.2.2.2.2.1 p hp)).1
  have hΩ2 := bncdALG_lapse_second hD hΩ hs.2.2.2.2.2.1 hp
  refine ⟨?_,?_,?_⟩
  · have ha : A = fun q => (Λ/2)*(Ω q*r q) := by funext q; dsimp [A]; ring
    dsimp only [dV,ell]
    rw [ha]
    rw [bncdTU_second_const_mul hD (hΩ.mul hr2) (Λ/2) hp,
      bncdTU_second_product hD hΩ hr2 hp,hΩ1,hΩ2]
    ring
  · have he : EqOn (fun q => 2*(r q*G q))
        (fun q => (-1)*(partialU D r q*dV φ q+dV r q*partialU D φ q)) D := by
      intro q hq
      dsimp [G,scalarWaveSource]
      field_simp [hr q hq]
      dsimp [dV]
      ring
    have he' : EqOn (dV (fun q => 2*(r q*G q)))
        (dV (fun q => (-1)*(partialU D r q*dV φ q+dV r q*partialU D φ q))) D :=
      fun q hq => Calc.partialV_congr he hq
    have he2 := Calc.partialV_congr he' hp
    dsimp only [dV] at he2 ⊢
    change partialV D (partialV D (fun q => 2*(r q*G q))) p =
      partialV D (partialV D (fun q => (-1)*(partialU D r q*dV φ q+
        partialV D r q*partialU D φ q))) p at he2
    rw [bncdTU_second_const_mul hD (hr2.mul hG) 2 hp,
      bncdTU_second_product hD hr2 hG hp,
      bncdTU_second_const_mul hD ((hur.mul hvp).add (hvr.mul hup)) (-1) hp,
      bncdTU_second_add hD (hur.mul hvp) (hvr.mul hup) hp,
      bncdTU_second_product hD hur hvp hp,bncdTU_second_product hD hvr hup hp,
      hUR hp,hUP hp,hUR2,hUP2] at he2
    apply (eq_div_iff (mul_ne_zero (by norm_num) (hr p hp))).mpr
    dsimp [dV] at he2 ⊢
    nlinarith only [he2]
  · dsimp only [dV,ell]
    have he : (fun q => -partialU D φ q*partialV D φ q+(Λ/2)*Ω q) =
        (fun q => (-1)*(partialU D φ q*partialV D φ q)+(Λ/2)*Ω q) := by
      funext q
      ring
    rw [he]
    rw [bncdTU_second_add hD (contDiffOn_const.mul (hup.mul hvp))
        (contDiffOn_const.mul hΩ) hp,
      bncdTU_second_const_mul hD (hup.mul hvp) (-1) hp,
      bncdTU_second_product hD hup hvp hp,
      bncdTU_second_const_mul hD hΩ (Λ/2) hp,hUP hp,hUP2,hΩ2]
    ring

end CriticalCollapse.BnChainB
