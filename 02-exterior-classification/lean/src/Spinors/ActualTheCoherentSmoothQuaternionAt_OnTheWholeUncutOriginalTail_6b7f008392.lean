import integration_tod3.SpinActualTheWholeSphericalEndHasOneCoherentSignedSpinFrameInsideTheActualGlobalStarSpinBundle
import integration_tod3.SpinActualTheReferenceReadOfTheWholeAnnularFrameComesFromTrueSmoothQuaternionsInTheOriginalExteriorChart

namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Tod4 SpinClifford PairedGeometry RestHarmonic
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7900000
variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}

structure ActualGenuineWholeTailSpinFrame (F:ActualC30RMarkedSpinLift A) (e:OpenPartialHomeomorph M SpaceModel) where
  Q:M→SpaceModel→NativeSpinQuaternion
  scalar:∀p,ContDiffOn ℝ ∞ (fun y=>(Q p y).1) (actualSpinAnnularChartOverlap e (A.chart p))
  vec:∀p j,ContDiffOn ℝ ∞ (fun y=>(Q p y).2 j) (actualSpinAnnularChartOverlap e (A.chart p))
  norm:∀p x,x∈e.source→x∈(A.chart p).source→nativeSpinQNorm (Q p (e x))=1
  matrix:∀p x,x∈e.source→x∈(A.chart p).source→nativeSpinQMatrix (Q p (e x))=
    actualSpinOrientedAnnularNormalize (actualSpinAnnulusPhysicalFrameCovectors F.asPhysicalPrelift e p (e x))
  compatible:∀p r x,x∈e.source→x∈(A.chart p).source→x∈(A.chart r).source→
    nativeSpinQProduct (F.lift p r x) (Q p (e x))=Q r (e x)

theorem actual_spin_the_real_marked_cartesian_end_extends_the_chosen_star_spin_structure_smoothly_whenever_it_is_one_genuine_spherical_collar
    (F:ActualC30RMarkedSpinLift A) (e:OpenPartialHomeomorph M SpaceModel) (C:ActualTopologicalProductCollar M ActualEndUnitSphere)
    (base:C.U) (src:e.source=(C.U:Set M))
    (sc:∀p,(actualSpinAnnularChartOverlap e (A.chart p):Set SpaceModel).Nonempty→SimplyConnectedSpace (actualSpinAnnularChartOverlap e (A.chart p)))
    (fwd:∀p,ContDiffOn ℝ ∞ (actualSpinAnnularForward e (A.chart p)) (actualSpinAnnularChartOverlap e (A.chart p)))
    (back:∀p,ContDiffOn ℝ ∞ (actualSpinAnnularForward (A.chart p) e) (actualSpinAnnularChartOverlap (A.chart p) e)):
    Nonempty (ActualGenuineWholeTailSpinFrame F e):=by
  classical
  obtain ⟨B,L,w,lr,l0,l1,mat⟩:=actual_spin_the_global_physical_annular_chart_yields_smooth_native_quaternion_reads_and_their_exact_intrinsic_frame_matrices F.asPhysicalPrelift e sc fwd back
  obtain ⟨q,loc,_,un,comp⟩:=actual_spin_the_external_spherical_frame_really_extends_the_global_native_spin_lift_with_locally_constant_signs_in_every_old_star F C base B (w.trans src)
  let g:SpaceModel→C.U:=fun y=>if h:e.symm y∈(C.U:Set M) then ⟨e.symm y,h⟩ else base
  have target (y:SpaceModel) (hy:y∈e.target):e.symm y∈(C.U:Set M):=src ▸ e.map_target hy
  have gv (y:SpaceModel) (hy:y∈e.target):(g y).val=e.symm y:=by
    unfold g
    split
    · rfl
    · rename_i h;exact (h (target y hy)).elim
  have gc (y:SpaceModel) (hy:y∈e.target):ContinuousAt g y:=by
    have v:ContinuousAt (fun z=>(g z).val) y:=(e.continuousAt_symm hy).congr_of_eventuallyEq ((e.open_target.eventually_mem hy).mono (fun z hz=>gv z hz))
    exact tendsto_subtype_rng.mpr v
  let Q:=fun p y=>actualSpinLiftSign (q p (g y)) (L p y)
  have localG (p:M) (y:SpaceModel) (hy:y∈(actualSpinAnnularChartOverlap e (A.chart p):Set SpaceModel)):
      Q p=ᶠ[𝓝 y] fun z=>actualSpinLiftSign (q p (g y)) (L p z):=by
    have hp:(g y).val∈(A.chart p).source:=by rw [gv _ hy.1];exact hy.2
    filter_upwards [(gc y hy.1).eventually (loc p (g y) hp)] with z hz
    dsimp only [Q];rw [hz]
  have sx (p:M) (y:SpaceModel) (hy:y∈(actualSpinAnnularChartOverlap e (A.chart p):Set SpaceModel)):
      ContDiffAt ℝ ∞ (fun z=>(Q p z).1) y ∧ ∀j,ContDiffAt ℝ ∞ (fun z=>(Q p z).2 j) y:=by
    have n:=(actualSpinAnnularChartOverlap e (A.chart p)).isOpen.mem_nhds hy
    have l:=(l0 p y hy).contDiffAt n
    have v:=fun j=>(l1 p j y hy).contDiffAt n
    have close:=localG p y hy
    by_cases h:q p (g y)=0
    · have eq:Q p=ᶠ[𝓝 y] L p:=by simpa only [actualSpinLiftSign,ite_eq_left h] using close
      exact ⟨l.congr_of_eventuallyEq (eq.fun_comp Prod.fst),fun j=>(v j).congr_of_eventuallyEq (eq.fun_comp (fun z=>z.2 j))⟩
    · have eq:Q p=ᶠ[𝓝 y] fun z=> -(L p z):=by simpa only [actualSpinLiftSign,ite_eq_right h] using close
      exact ⟨l.neg.congr_of_eventuallyEq (eq.fun_comp Prod.fst),fun j=>(v j).neg.congr_of_eventuallyEq (eq.fun_comp (fun z=>z.2 j))⟩
  have collar {x:M} (hx:x∈e.source):x∈(C.U:Set M):=by rw [←src];exact hx
  have pin (p x:M) (hx:x∈e.source):Q p (e x)=actualSpinLiftSign (q p ⟨x,collar hx⟩) (B.reference p x):=by
    have eq:g (e x)=⟨x,collar hx⟩:=Subtype.ext ((gv (e x) (e.map_source hx)).trans (e.left_inv hx))
    dsimp only [Q];rw [eq,lr]
  refine ⟨⟨Q,(fun p y hy=>(sx p y hy).1.contDiffWithinAt),(fun p j y hy=>((sx p y hy).2 j).contDiffWithinAt),?_,?_,?_⟩⟩
  · intro p x hx hp
    rw [pin p x hx];exact (un p ⟨x,collar hx⟩ hp).1
  · intro p x hx hp
    rw [pin p x hx];exact ((un p ⟨x,collar hx⟩ hp).2).trans (mat p x hx hp)
  · intro p r x hx hp hr
    rw [pin p x hx,pin r x hx];exact comp p r ⟨x,collar hx⟩ hp hr

def ActualGenuineWholeTailSpinFrame.write {F:ActualC30RMarkedSpinLift A} {e:OpenPartialHomeomorph M SpaceModel}
    (T:ActualGenuineWholeTailSpinFrame F e) (x:M) (z:Spin):F.PhysicalFiber x:=
  F.write ⟨x,A.memSource x⟩ (nativeSpinQAction (T.Q x (e x)) z)

theorem ActualGenuineWholeTailSpinFrame.actual_distinguished_spinor_has_one_genuine_value_in_every_old_physical_fibre
    {F:ActualC30RMarkedSpinLift A} {e:OpenPartialHomeomorph M SpaceModel} (T:ActualGenuineWholeTailSpinFrame F e)
    (x:M) (hx:x∈e.source) (z:Spin):
    (∀p (hp:x∈(A.chart p).source),F.read ⟨p,hp⟩ (T.write x z)=nativeSpinQAction (T.Q p (e x)) z) ∧
      F.squaredNorm (T.write x z)=sqSpin z:=by
  have read (p:M) (hp:x∈(A.chart p).source):F.read ⟨p,hp⟩ (T.write x z)=nativeSpinQAction (T.Q p (e x)) z:=by
    change nativeSpinQAction (F.lift x p x) (nativeSpinQAction (T.Q x (e x)) z)=_
    rw [actual_c30r_spin_quaternion_compose,T.compatible x p x hx (A.memSource x) hp]
  refine ⟨read,?_⟩
  change sqSpin (nativeSpinQAction (T.Q x (e x)) z)=_
  rw [actual_c30r_spin_quaternion_norm,T.norm x x hx (A.memSource x),one_mul]

#print axioms actual_spin_the_real_marked_cartesian_end_extends_the_chosen_star_spin_structure_smoothly_whenever_it_is_one_genuine_spherical_collar
#print axioms ActualGenuineWholeTailSpinFrame.actual_distinguished_spinor_has_one_genuine_value_in_every_old_physical_fibre
end
end EMClassification.Tod3.SpinObstruction