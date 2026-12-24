import integration_tod3.PairedFluxActualArbitraryBookSwitch
import integration_tod3.RestActualPhysicalVectorDivergenceProduction
import integration_tod3.PairedFluxActualPartitionToStokes

/-! The switched current for the manuscript's two actual scalar
amplitudes. Both constituent vectors are global genuine spatial
vectors and both scalar branches are read from the same two
physical functions; the switch is not independently selected in
different charts. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford PairedGeometry RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def actualPairedWrittenPhysicalSwitch
    (v w t : M→ℝ) (vs : restActualSpatialWrittenSmooth A v)
    (ws : restActualSpatialWrittenSmooth A w) (ts : restActualSpatialWrittenSmooth A t)
    (E Z : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x)) : ActualWrittenSwitchedField A where
  left := fun p=>actualPairedSwitchA (v ∘ (A.chart p).symm) (w ∘ (A.chart p).symm)
  right := fun p=>actualPairedSwitchB (v ∘ (A.chart p).symm) (w ∘ (A.chart p).symm)
    (t ∘ (A.chart p).symm)
  E := fun p y i=>2*E.vector p y i
  J := fun p y i=> -actualPairedSwitchW (v ∘ (A.chart p).symm) (w ∘ (A.chart p).symm) y*Z.vector p y i
  smoothLeft := fun p=>((vs p).pow 2).sub ((ws p).pow 2)
  smoothRight := fun p=>(ts p).mul (((vs p).pow 2).add ((ws p).pow 2))
  smoothE := fun p i=>contDiffOn_const.mul (((restActualSpatialAxisRead i).contDiff).comp_contDiffOn (E.smooth p))
  smoothJ := fun p i=>((((vs p).pow 2).add ((ws p).pow 2)).neg).mul
    (((restActualSpatialAxisRead i).contDiff).comp_contDiffOn (Z.smooth p))
  symMetric := sym
  transitionSmooth := tr
  leftRead := by
    intro p q x hx
    simp only [actualPairedSwitchA,Function.comp_apply,(A.chart p).left_inv hx.1,(A.chart q).left_inv hx.2]
  rightRead := by
    intro p q x hx
    simp only [actualPairedSwitchB,actualPairedSwitchW,Function.comp_apply,
      (A.chart p).left_inv hx.1,(A.chart q).left_inv hx.2]
  ERead := by
    intro p q x hx
    let F := A.transition p q
    let V := fun y i=>E.vector q y i
    let J := actualSpatialJacobian F (A.chart p x)
    have P := rest_actual_native_vector_jacobian_push_is_pull E.vector E.changes hx
    change (2:ℝ) • (fun i=>E.vector p (A.chart p x) i)=
      J⁻¹.mulVec ((2:ℝ) • V (F (A.chart p x)))
    rw [Matrix.mulVec_smul]
    exact congrArg (fun k : Tangent=>(2:ℝ) • k) P
  JRead := by
    intro p q x hx
    let F := A.transition p q
    let V := fun y i=>Z.vector q y i
    let J := actualSpatialJacobian F (A.chart p x)
    let Q := -(v x^2+w x^2)
    have P := rest_actual_native_vector_jacobian_push_is_pull Z.vector Z.changes hx
    change (-(v ((A.chart p).symm (A.chart p x))^2+w ((A.chart p).symm (A.chart p x))^2)) •
      (fun i=>Z.vector p (A.chart p x) i)=
      J⁻¹.mulVec ((-(v ((A.chart q).symm (F (A.chart p x)))^2+
        w ((A.chart q).symm (F (A.chart p x)))^2)) • V (F (A.chart p x)))
    have R : F (A.chart p x)=A.chart q x := A.transition_reads hx.1
    rw [Matrix.mulVec_smul,(A.chart p).left_inv hx.1,R,(A.chart q).left_inv hx.2]
    change Q • (fun i=>Z.vector p (A.chart p x) i)=Q • J⁻¹.mulVec (V (A.chart q x))
    change (fun i=>Z.vector p (A.chart p x) i)=J⁻¹.mulVec (V (F (A.chart p x))) at P
    rw [R] at P
    exact congrArg (fun k : Tangent=>Q • k) P

theorem actual_intrinsic_read_from_real_vector
    (Z : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target) :
    actualHorizontalIntrinsicDivergence (A.metric p) (fun z i=>Z.vector p z i) y=
      Z.divergence ((A.chart p).symm y) := by
  have D := rest_actual_written_vector_divergence_is_true_density Z.vector Z.smooth sym p y hy
  rw [Z.actual_div p y hy] at D
  exact (mul_left_cancel₀ (Real.sqrt_pos.mpr (A.metricPositive p y hy)).ne' D).symm

theorem actual_paired_physical_switch_reads_original_book
    (v w t : M→ℝ) (vs : restActualSpatialWrittenSmooth A v)
    (ws : restActualSpatialWrittenSmooth A w) (ts : restActualSpatialWrittenSmooth A t)
    (E Z : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (p x : M) (px : x∈(A.chart p).source)
    (S : ActualPairSlot) (e X : V3) (b : ℝ)
    (teq : t x=S.t)
    (eeq : (fun i=>E.vector p (A.chart p x) i)=
      (actualSpinFrame (A.metric p (A.chart p x))).mulVec (EStar S e b))
    (Zeq : (fun i=>Z.vector p (A.chart p x) i)=
      (actualSpinFrame (A.metric p (A.chart p x))).mulVec (cross3 X S.c)) :
    let q := A.chart p
    let y := q x
    let D := fun (u : M→ℝ)=>actualNativeFrameD (A.metric p) (u ∘ q.symm) y
    (actualPairedWrittenPhysicalSwitch v w t vs ws ts E Z sym tr).readIntrinsic x=
      switchedDivergence S e X (D t) (D v) (D w) b (v x) (w x) (E.divergence x) (Z.divergence x) := by
  intro q y D
  let W := actualPairedWrittenPhysicalSwitch v w t vs ws ts E Z sym tr
  let u := v ∘ q.symm
  let l := w ∘ q.symm
  let a := t ∘ q.symm
  let e' := fun y i=>E.vector p y i
  let Z' := fun y i=>Z.vector p y i
  have yq : y∈q.target := q.map_source px
  have xy : q.symm y=x := q.left_inv px
  have uv : u y=v x := congrArg v xy
  have lw : l y=w x := congrArg w xy
  have atx : a y=t x := congrArg t xy
  have cd (s : M→ℝ) (C : restActualSpatialWrittenSmooth A s) :
      DifferentiableAt ℝ (s ∘ q.symm) y :=
    ((C p y yq).contDiffAt (q.open_target.mem_nhds yq)).differentiableAt (by simp)
  have vec (J : RestActualSpatialDivergenceField A) (i : Ix3) :
      DifferentiableAt ℝ (fun z=>J.vector p z i) y :=
    ((restActualSpatialAxisRead i).contDiff.contDiffAt.comp y
      ((J.smooth p).contDiffAt (q.open_target.mem_nhds yq))).differentiableAt (by simp)
  have L := actual_native_arbitrary_paired_switch_density_is_book (A.metric p) y
    u l a (cd v vs) (cd w ws) (cd t ts) e' Z' (vec E) (vec Z) S e X b
    (atx.trans teq) eeq Zeq
  change W.readIntrinsic x = _
  have R := W.actual_same_intrinsic_scalar x p x ⟨A.memSource x,px⟩
  change W.readIntrinsic x=actualNativeSwitchIntrinsicDensity (A.metric p)
    (actualPairedSwitchA u l) (actualPairedSwitchB u l a)
    (fun z=>(2:ℝ) • e' z) (fun z=>(-actualPairedSwitchW u l z) • Z' z) y at R
  rw [R,L]
  change switchedDivergence S e X (D t) (D v) (D w) b (u y) (l y)
    (actualHorizontalIntrinsicDivergence (A.metric p) e' y)
    (actualHorizontalIntrinsicDivergence (A.metric p) Z' y)=_
  rw [uv,lw,actual_intrinsic_read_from_real_vector E sym p y yq,
    actual_intrinsic_read_from_real_vector Z sym p y yq,xy]

#print axioms actualPairedWrittenPhysicalSwitch
#print axioms actual_paired_physical_switch_reads_original_book
end
end EMClassification.Tod3.SwitchedFlux