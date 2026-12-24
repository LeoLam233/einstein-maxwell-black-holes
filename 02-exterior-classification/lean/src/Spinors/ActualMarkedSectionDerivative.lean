import integration_tod3.SpinActualMarkedAtlasConnection
import integration_tod3.SpinActualMarkedLocalTests

/-! The two written restrictions of one physical section carry
one and the same covariant derivative. This consumes the actual
differentiated lift and the actual nonlinear Jacobian. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000

theorem actual_native_spin_axis_partial_comp
    (f : SpaceModel→SpaceModel) (u : SpaceModel→Spin) (x : SpaceModel) (i : Ix3)
    (hf : DifferentiableAt ℝ f x) (hu : ∀ a,DifferentiableAt ℝ (fun y=>u y a) (f x)) :
    actualNativeSpinPartial i (u ∘ f) x=
      ∑ b,actualNativeSpatialJacobian f x b i • actualNativeSpinPartial b u (f x) := by
  funext a
  unfold actualNativeSpinPartial
  change fderiv ℝ ((fun y=>u y a) ∘ f) x (endUnitAxis i)=_
  rw [((hu a).hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  change (fderiv ℝ (fun y=>u y a) (f x)) (fderiv ℝ f x (endUnitAxis i))=_
  rw [←sum_smul_endUnitAxis (fderiv ℝ f x (endUnitAxis i))]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    actualNativeSpatialJacobian,actual_spatial_transfer_axis]

def actualMarkedConnectionSpinLinear (z : Spin) : SpinRealMatrix→ₗ[ℝ]Spin where
  toFun := fun Q=>writtenSpinConnection (actualSpinSkewCoefficients Q) z
  map_add' Q R := by
    have slots : actualSpinSkewCoefficients (Q+R)=actualSpinSkewCoefficients Q+actualSpinSkewCoefficients R := by
      funext i
      fin_cases i <;> rfl
    rw [slots,actual_lift_add_rotation]
  map_smul' c Q := by
    funext a
    fin_cases a <;> apply Complex.ext <;>
      simp only [actualSpinSkewCoefficients,writtenSpinConnection,Matrix.smul_apply,Complex.real_smul,
        Pi.smul_apply,smul_eq_mul,RingHom.id_apply] <;> spin_components

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem writtenSection_at_actual_point (F : ActualC30RMarkedSpinLift A)
    (s : ∀ x,F.PhysicalFiber x) {p x : M} (hp : x∈(A.chart p).source) :
    F.writtenSection s p (A.chart p x)=F.read ⟨p,hp⟩ (s x) := by
  unfold writtenSection
  rw [dite_eq_left ((A.chart p).map_source hp)]
  let X := (A.chart p).source
  have same : (⟨(A.chart p).symm (A.chart p x),(A.chart p).map_target ((A.chart p).map_source hp)⟩ : X)=
      ⟨x,hp⟩ := Subtype.ext ((A.chart p).left_inv hp)
  exact congrArg (fun y : X=>F.read ⟨p,y.property⟩ (s y.val)) same

theorem writtenSection_reads_same_physical_overlap (F : ActualC30RMarkedSpinLift A)
    (s : ∀ x,F.PhysicalFiber x) {p q : M} {y : SpaceModel}
    (hy : y∈(A.spinOverlap p q : Set SpaceModel)) :
    F.writtenSection s q (A.transition p q y)=
      nativeSpinQAction (F.writtenLift p q y) (F.writtenSection s p y) := by
  let x := (A.chart p).symm y
  have hp : x∈(A.chart p).source := (A.chart p).map_target hy.1
  have hq : x∈(A.chart q).source := hy.2
  have e : A.chart p x=y := (A.chart p).right_inv hy.1
  change F.writtenSection s q (A.chart q x)=_
  rw [F.writtenSection_at_actual_point s hq,←e,F.writtenSection_at_actual_point s hp]
  rw [F.read_actual_overlap ⟨p,hp⟩ ⟨q,hq⟩]
  change nativeSpinQAction (F.lift p q x) (F.read ⟨p,hp⟩ (s x))=
    nativeSpinQAction (F.lift p q ((A.chart p).symm (A.chart p x))) (F.read ⟨p,hp⟩ (s x))
  rw [(A.chart p).left_inv hp]

theorem actual_same_section_covariant_gradient_reads_overlap
    (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x)
    {p q x : M} (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (dp : ∀ a,DifferentiableAt ℝ (fun y=>F.writtenSection s p y a) (A.chart p x))
    (dq : ∀ a,DifferentiableAt ℝ (fun y=>F.writtenSection s q y a) (A.chart q x)) (i : Ix3) :
    let z := A.chart p x
    let f := A.transition p q
    ∑ a,actualNativeSpatialJacobian f z a i • F.frameSpinCov q a (F.writtenSection s q) (f z)=
      nativeSpinQAction (F.writtenLift p q z) (F.frameSpinCov p i (F.writtenSection s p) z) := by
  let z := A.chart p x
  let f := A.transition p q
  let L := F.writtenLift p q
  let u := F.writtenSection s p
  let v := F.writtenSection s q
  let w := fun y=>nativeSpinQAction (L y) (u y)
  let Jcol (a : Ix3) := actualNativeSpatialJacobian f z a i
  let T := ∑ a,Jcol a • F.frameGamma q a (f z)
  have E : f z=A.chart q x := A.transition_reads hp
  have P : z∈(A.spinOverlap p q : Set SpaceModel) := by
    refine ⟨(A.chart p).map_source hp,?_⟩
    change (A.chart p).symm (A.chart p x)∈(A.chart q).source
    rwa [(A.chart p).left_inv hp]
  have near : ∀ᶠ y in 𝓝 z,y∈(A.spinOverlap p q : Set SpaceModel) :=
    (A.spinOverlap p q).isOpen.mem_nhds P
  have g : (v ∘ f)=ᶠ[𝓝 z] w := near.mono (fun _ hy=>F.writtenSection_reads_same_physical_overlap s hy)
  have sub : actualNativeSpinPartial i (v ∘ f) z=actualNativeSpinPartial i w z := by
    funext a
    have g₀ : (fun y=>v (f y) a)=ᶠ[𝓝 z](fun y=>w y a) := g.mono (fun _ h=>congrFun h a)
    exact congrArg (fun D : SpaceModel→L[ℝ]ℂ=>D (endUnitAxis i)) g₀.fderiv_eq
  have d : ∀ a,DifferentiableAt ℝ (fun y=>v y a) (f z) := E.symm ▸ dq
  have J : DifferentiableAt ℝ f z := A.transitionDiff p q x ⟨hp,hq⟩
  have sums :
      (∑ a,Jcol a • F.frameSpinCov q a v (f z))=
        actualNativeSpinPartial i (v ∘ f) z+writtenSpinConnection (actualSpinSkewCoefficients T) (v (f z)) := by
    have G := actual_native_spin_axis_partial_comp f v z i J d
    have S := map_sum (actualMarkedConnectionSpinLinear (v (f z)))
      (fun a=>Jcol a • F.frameGamma q a (f z)) Finset.univ
    change actualMarkedConnectionSpinLinear (v (f z)) T=
      ∑ a,actualMarkedConnectionSpinLinear (v (f z)) (Jcol a • F.frameGamma q a (f z)) at S
    simp only [map_smul] at S
    change writtenSpinConnection (actualSpinSkewCoefficients T) (v (f z))=
       ∑ a,Jcol a • writtenSpinConnection (actualSpinSkewCoefficients (F.frameGamma q a (f z))) (v (f z)) at S
    rw [G,S]
    simp only [frameSpinCov,smul_add,Finset.sum_add_distrib,Jcol]
  change (∑ a,Jcol a • F.frameSpinCov q a v (f z))=_
  rw [sums,sub]
  have P₀ : v (f z)=w z := g.self_of_nhds
  rw [P₀]
  exact F.actual_same_marked_spin_covariant_derivative_along_change hp hq smooth u dp i

#print axioms writtenSection_reads_same_physical_overlap
#print axioms actual_same_section_covariant_gradient_reads_overlap
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford