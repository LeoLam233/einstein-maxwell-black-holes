import TOD2_REALIZATION_ACTUAL_FINITE_CLOCK_OBSERVABLE_GEOMETRY_R2
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Read the price from the actual differential of the model maps on
the actual tangent bundle. This is the link from pointwise light
cones to a physical clock on every differentiable causal piece. -/
namespace EMClassification
open Set Filter Function Metric
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

variable {M:Type*} [MetricSpace M] [ChartedSpace SpaceTimeModel M]
variable {n:ℕ}

theorem actual_manifold_observable_along_same_piece_has_chart_derivative
    (c:ℝ→M) (F:M→ℝ) (s:ℝ) (C:MDifferentiableAt RModel STModel c s)
    (J:MDifferentiableAt STModel RModel F (c s)) :
    HasDerivAt (F∘c) (mfderiv STModel RModel F (c s) (velocity c s)) s := by
  have E := (mdifferentiableAt_iff_differentiableAt.mp (J.comp s C)).hasFDerivAt.hasDerivAt
  rw [←mfderiv_eq_fderiv,mfderiv_comp s J C] at E
  exact E

def actualManifoldClockScalarDifferential
    (F:M→ℝ) (x:M) (v:TVec x) : ℝ :=
  mfderiv STModel RModel F x v

theorem actual_physical_clock_geometry_from_same_manifold_observables
    (g:MetricField M) (V:(x:M)→TVec x) (D:Set M) (T:M→ℝ) (J:Fin n→M→ℝ) (K:ℝ)
    (TC:Continuous T) (JC:∀i,Continuous (J i))
    (TD:∀x∈D,MDifferentiableAt STModel RModel T x)
    (JD:∀i x,x∈D→MDifferentiableAt STModel RModel (J i) x)
    (Geom:∀x y:D,dist x y≤‖fun i=>J i y-J i x‖)
    (Rates:∀x∈D,∀v:TVec x,FutureCausal g V x v→
      0<actualManifoldClockScalarDifferential T x v∧
      ∀i,|actualManifoldClockScalarDifferential (J i) x v|≤K*actualManifoldClockScalarDifferential T x v)
    (K0:0≤K) :
    ActualPhysicalClockGeometry g V D (T∘Subtype.val) K := by
  apply actual_physical_clock_geometry_from_real_observable_derivatives g V D T J K TC JC Geom _ K0
  intro c m E
  refine ⟨fun s=>mfderiv STModel RModel T (c s) (velocity c s),
    fun i s=>mfderiv STModel RModel (J i) (c s) (velocity c s),?_⟩
  intro s S
  have x : c s∈D := m ⟨S.1.le,S.2.le⟩
  have C := E s S
  have h := Rates (c s) x (velocity c s) C.2
  exact ⟨actual_manifold_observable_along_same_piece_has_chart_derivative c T s C.1 (TD _ x),
    h.1,fun i=>⟨actual_manifold_observable_along_same_piece_has_chart_derivative c (J i) s C.1 (JD i _ x),
      h.2 i⟩⟩

end
end EMClassification
#print axioms EMClassification.actual_manifold_observable_along_same_piece_has_chart_derivative
#print axioms EMClassification.actual_physical_clock_geometry_from_same_manifold_observables
