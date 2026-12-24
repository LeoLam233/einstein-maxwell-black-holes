import TOD2_REALIZATION_ACTUAL_EUCLIDEAN_OPEN_SUBTYPE_COLUMNS_R3
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_FULL_MAXWELL_R13
import TOD2_REALIZATION_ACTUAL_ELECTROVAC_OPEN_GERM_REWRITE
import TOD2_REALIZATION_ACTUAL_CLOCK_NEGATIVE_LINE_LORENTZ_FRAME_R5

/-! The original MP exterior is an open submanifold of the actual
four-axis ambient space. Its genuine charted physical metric and
Faraday tensor are the same fields as the Cartesian electrovac
calculation, at every point and on every chart germ. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace Matrix ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

def actualMPExteriorOpen (P:MPCenters k) : Opens E :=
  ⟨normMPNativeSpatialProjection ⁻¹' (range P.center)ᶜ,
    (Set.finite_range P.center).isClosed.isOpen_compl.preimage normMPNativeSpatialProjection.continuous⟩

theorem actual_mp_exterior_in_original_spatial_model (P:MPCenters k)
    (x:P.actualMPExteriorOpen) : ∀j,normMPNativeSpatialProjection x.val≠P.center j :=
  fun j h=>x.property ⟨j,h.symm⟩

def actualMPManifoldExteriorMetric (P:MPCenters k) : MetricField P.actualMPExteriorOpen :=
  fun x=>chartB P.actualMPFullNativeMetric x.val

def actualMPManifoldExteriorFaraday (P:MPCenters k) : MetricField P.actualMPExteriorOpen :=
  fun x=>chartB P.actualMPFullNativeFaraday x.val

def actualMPManifoldExteriorObserver (P:MPCenters k) (x:P.actualMPExteriorOpen) : TVec x :=
  eAxis 0

theorem actual_mp_manifold_ext_observer_continuous (P:MPCenters k) :
    ContinuousDirection P.actualMPManifoldExteriorObserver := by
  intro p
  let e:=extChartAt STModel p
  have hC : ContinuousOn (fun _:E=>eAxis 0) e.target := continuousOn_const
  refine hC.congr ?_
  intro z _
  have h : (e:P.actualMPExteriorOpen→E)=Subtype.val :=
    funext (actual_euclidean_open_subtype_forward_reads_the_original_value P.actualMPExteriorOpen p)
  have hD : (show E→L[ℝ]E from mfderiv STModel STModel e (e.symm z)) =
      mfderiv STModel STModel (Subtype.val:P.actualMPExteriorOpen→E) (e.symm z) :=
    congrArg (fun f:P.actualMPExteriorOpen→E=>(show E→L[ℝ]E from mfderiv STModel STModel f (e.symm z))) h
  exact (congrArg (fun L:E→L[ℝ]E=>L (eAxis 0)) hD).trans
    (actual_euclidean_open_subtype_inclusion_derivative_is_true_identity P.actualMPExteriorOpen (e.symm z) _)

theorem actual_mp_manifold_ext_physically_written_slots (P:MPCenters k)
    (G:Cov2) (p:P.actualMPExteriorOpen) :
    EqOn (coordTensor (fun (x:P.actualMPExteriorOpen)=>chartB G x.val) p) G
      (extChartAt STModel p).target := by
  intro z Z
  ext i j
  obtain ⟨V,X⟩:=actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns
    P.actualMPExteriorOpen p z Z (eAxis i)
  have Y:=(actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns
    P.actualMPExteriorOpen p z Z (eAxis j)).2
  unfold coordTensor
  dsimp only at V X Y ⊢
  rw [X,Y,V]
  exact chartB_axes G z i j

theorem actual_mp_manifold_ext_original_equations (P:MPCenters k) :
    PhysicalEquations P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorFaraday := by
  intro p z Z
  let O:=(extChartAt STModel p).target
  have xz := (actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns
    P.actualMPExteriorOpen p z Z 0).1
  let x:= (extChartAt STModel p).symm z
  let y:P.Exterior:=⟨normMPNativeSpatialProjection x.val,P.actual_mp_exterior_in_original_spatial_model x⟩
  have h : normMPNativeSpatialProjection z=y.val:=congrArg normMPNativeSpatialProjection xz.symm
  exact (converse_actual_electrovac_rewrites_same_open_overlap
    (coordTensor P.actualMPManifoldExteriorMetric p) (coordTensor P.actualMPManifoldExteriorFaraday p)
    _ _ O (isOpen_extChartAt_target p)
    (P.actual_mp_manifold_ext_physically_written_slots _ p)
    (P.actual_mp_manifold_ext_physically_written_slots _ p) z Z).2
    (P.actualMP_EinsteinMaxwellAt_on_true_exterior z y h)

theorem actual_mp_manifold_ext_metric_bilinear (P:MPCenters k)
    (x:P.actualMPExteriorOpen) (u v:TVec x) :
    P.actualMPManifoldExteriorMetric x u v=
      P.metric (axisRead 0 x.val,⟨normMPNativeSpatialProjection x.val,
        P.actual_mp_exterior_in_original_spatial_model x⟩)
        (axisRead 0 u,normMPNativeSpatialProjection u) (axisRead 0 v,normMPNativeSpatialProjection v) := by
  let y : P.Exterior:=⟨normMPNativeSpatialProjection x.val,P.actual_mp_exterior_in_original_spatial_model x⟩
  let a:E:=u
  let b:E:=v
  change chartB P.actualMPFullNativeMetric x.val a b =
    P.metric (axisRead 0 x.val,y) (axisRead 0 a,normMPNativeSpatialProjection a)
      (axisRead 0 b,normMPNativeSpatialProjection b)
  rw [chartB_eval]
  have Q : P.actualMPFullNativeMetric x.val=mpStaticNativeMetric (P.H y) :=
    congrArg mpStaticNativeMetric (P.actualMPAmbientH_is_original_H y)
  rw [Q]
  have Z : P.metric (axisRead 0 x.val,y) (axisRead 0 a,normMPNativeSpatialProjection a)
      (axisRead 0 b,normMPNativeSpatialProjection b)=
      -((P.H y)^2)⁻¹*a 0*b 0+(P.H y)^2*(a 1*b 1+a 2*b 2+a 3*b 3) := by
    change -(P.H y)^(-2:ℤ)*a 0*b 0+(P.H y)^2*(∑i:Ix3,a i.succ*b i.succ)=_
    rw [show (P.H y)^(-2:ℤ)=((P.H y)^2)⁻¹ by simp,Fin.sum_univ_three]
    rfl
  rw [Z]
  simp [Fin.sum_univ_four,mpStaticNativeMetric,norm_MP_stress4_cases_1,
    norm_MP_stress4_cases_2,norm_MP_stress4_cases_3]
  all_goals ring

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.actual_mp_exterior_in_original_spatial_model
#print axioms EMClassification.MPCenters.actual_mp_manifold_ext_observer_continuous
#print axioms EMClassification.MPCenters.actual_mp_manifold_ext_physically_written_slots
#print axioms EMClassification.MPCenters.actual_mp_manifold_ext_original_equations
#print axioms EMClassification.MPCenters.actual_mp_manifold_ext_metric_bilinear
