import Mathlib.Analysis.Calculus.ContDiff.Deriv
import C30RSeatSpin.OriginalPhysicalTheTrueCompactPlanarArcsAdmitOneProjectionWithOnlyFinitelyManyNondegenerateTangenciesR4
import C30RSeatSpin.OriginalPhysicalOneRealAngularDiscCanBeAddedToTheSameNativeCompactContourArrangementR2

/-! Each genuine boundary arc is still the actual old angular circle,
written in the chosen physical chart of the complementary face. The two
smooth chart transitions are exact local inverses, so the immersed circle
does not acquire a spurious zero tangent under this change of reader.
Consequently the finite projected critical set is obtained unconditionally
on any compact parameter subarc in that very chart. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

theorem the_same_original_contour_is_smooth_and_regular_in_any_receiving_actual_angular_chart
    (A B : ActualOriginalNativeAngularDiscSeed X)
    (na : A.chart=chartAt E A.center) (nb : B.chart=chartAt E B.center)
    (r t : ℝ) (r₀ : 0<r) (rB : r≤B.limit) (here : B.realCircle r t∈A.chart.source) :
    ContDiffAt ℝ ∞ (A.chart ∘ B.realCircle r) t ∧ deriv (A.chart ∘ B.realCircle r) t≠0 := by
  let a := A.chart
  let b := B.chart
  let C := B.realCircleColumn r
  let F := a ∘ b.symm
  let G := b ∘ a.symm
  let U := b.target∩b.symm ⁻¹' a.source
  let V := a.target∩a.symm ⁻¹' b.source
  let y := C t
  have byy : y∈b.target := B.fits _ (by
    change originalAngularDiscRadiusSq (B.chart B.center) (B.realCircleColumn r t)≤B.limit^2
    rw [B.realCircleColumn_radius]
    exact (sq_le_sq₀ r₀.le (r₀.le.trans rB)).2 rB)
  have uy : y∈U := ⟨byy,here⟩
  have vy : F y∈V := ⟨a.map_source here,by
    change a.symm (a (b.symm y))∈b.source
    have there : b.symm y∈a.source := uy.2
    rw [a.left_inv there]
    exact b.map_target byy⟩
  have Uo : IsOpen U := b.symm.continuousOn.isOpen_inter_preimage b.open_target a.open_source
  have Vo : IsOpen V := a.symm.continuousOn.isOpen_inter_preimage a.open_target b.open_source
  have Fs : ContDiffAt ℝ ∞ F y := by
    apply ContDiffOn.contDiffAt _ (Uo.mem_nhds uy)
    change ContDiffOn ℝ ∞ (A.chart ∘ B.chart.symm) (B.chart.target∩B.chart.symm ⁻¹' A.chart.source)
    rw [na,nb]
    exact original_actual_angular_chart_changes_are_smooth_in_their_own_native_two_coordinates _ _
  have Gs : ContDiffAt ℝ ∞ G (F y) := by
    apply ContDiffOn.contDiffAt _ (Vo.mem_nhds vy)
    change ContDiffOn ℝ ∞ (B.chart ∘ A.chart.symm) (A.chart.target∩A.chart.symm ⁻¹' B.chart.source)
    rw [na,nb]
    exact original_actual_angular_chart_changes_are_smooth_in_their_own_native_two_coordinates _ _
  have ff : DifferentiableAt ℝ F y := Fs.differentiableAt (by simp)
  have fg : DifferentiableAt ℝ G (F y) := Gs.differentiableAt (by simp)
  have inverse : G ∘ F=ᶠ[𝓝 y](id : E→E) := by
    filter_upwards [Uo.eventually_mem uy] with z hz
    change b (a.symm (a (b.symm z)))=z
    rw [a.left_inv hz.2,b.right_inv hz.1]
  have Ieq : (fderiv ℝ G (F y)).comp (fderiv ℝ F y)=ContinuousLinearMap.id ℝ E :=
    (fg.hasFDerivAt.comp y ff.hasFDerivAt).fderiv.symm.trans
      (inverse.fderiv_eq.trans (hasFDerivAt_id y).fderiv)
  have row : A.chart ∘ B.realCircle r=F ∘ C := rfl
  have sm : ContDiffAt ℝ ∞ C t := by
    unfold C ActualOriginalNativeAngularDiscSeed.realCircleColumn
    fun_prop
  refine ⟨row.symm ▸ Fs.comp t sm,?_⟩
  let v : E := (-r*Real.sin t,r*Real.cos t)
  have native := B.same_original_circle_angular_derivative_is_nonzero_and_has_zero_radial_read r₀ rB t
  have read : B.chart ∘ B.realCircle r=C :=
    funext fun k=>(B.same_real_circle_stays_in_its_chart_and_reads_its_native_columns r₀.le rB k).2
  have h0 : HasDerivAt C v t := read ▸ native.1
  have ht : HasDerivAt (A.chart ∘ B.realCircle r) ((fderiv ℝ F y) v) t :=
    row.symm ▸ ff.hasFDerivAt.comp_hasDerivAt_of_eq t h0 rfl
  rw [ht.deriv]
  intro zero
  have result := DFunLike.congr_fun Ieq v
  change (fderiv ℝ G (F y)) ((fderiv ℝ F y) v)=v at result
  rw [zero,map_zero] at result
  exact native.2.1 result.symm

theorem the_actual_compact_angular_arcs_in_one_genuine_face_chart_have_only_finitely_many_critical_points_in_one_and_the_same_projection
    {I : Type*} [Countable I] (A : ActualOriginalNativeAngularDiscSeed X)
    (D : I→ActualOriginalNativeAngularDiscSeed X) (r : I→ℝ) (K : I→Set ℝ)
    (na : A.chart=chartAt E A.center) (nb : ∀i,(D i).chart=chartAt E (D i).center)
    (bounds : ∀i,0<r i ∧ r i≤(D i).limit) (Kc : ∀i,IsCompact (K i))
    (genuine : ∀i t,t∈K i→(D i).realCircle (r i) t∈A.chart.source)
    (excluded : Set ℝ) (ec : excluded.Countable) (a b : ℝ) (ab : a<b) :
    ∃ h∈Ioo a b,h∉excluded ∧
      ∀i,let P := fun t : ℝ=>(A.chart ((D i).realCircle (r i) t)).1-
                               h*(A.chart ((D i).realCircle (r i) t)).2
      {t | t∈K i ∧ deriv P t=0}.Finite ∧
        ∀t∈K i,deriv P t=0→deriv (deriv P) t≠0 := by
  let c (i : I) := (D i).realCircle (r i)
  let w (i : I) := A.chart ∘ c i
  let d₁ (i : I) := deriv (fun t=>(w i t).1)
  let d₂ (i : I) := deriv (fun t=>(w i t).2)
  have regular (i : I) (t : ℝ) (located : c i t∈A.chart.source) :
      ContDiffAt ℝ ∞ (w i) t ∧ deriv (w i) t≠0 :=
    the_same_original_contour_is_smooth_and_regular_in_any_receiving_actual_angular_chart
      A (D i) na (nb i) (r i) t (bounds i).1 (bounds i).2 located
  have smooth₁ (i : I) (t : ℝ) (ht : t∈K i) : DifferentiableAt ℝ (d₁ i) t :=
    ((regular i t (genuine i t ht)).1.fst.derivWithin (m:=1) (by simp)).differentiableAt (by simp)
  have smooth₂ (i : I) (t : ℝ) (ht : t∈K i) : DifferentiableAt ℝ (d₂ i) t :=
    ((regular i t (genuine i t ht)).1.snd.derivWithin (m:=1) (by simp)).differentiableAt (by simp)
  have rows (i : I) (t : ℝ) (located : c i t∈A.chart.source) :
      HasDerivAt (fun u=>(w i u).1) (deriv (w i) t).1 t ∧
      HasDerivAt (fun u=>(w i u).2) (deriv (w i) t).2 t := by
    have hd := ((regular i t located).1.differentiableAt (by simp)).hasDerivAt
    exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd,
           (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd⟩
  have different (i : I) (t : ℝ) (ht : t∈K i) : d₁ i t≠0 ∨ d₂ i t≠0 := by
    by_contra! zero
    have J := rows i t (genuine i t ht)
    apply (regular i t (genuine i t ht)).2
    exact Prod.ext (J.1.deriv.symm.trans zero.1) (J.2.deriv.symm.trans zero.2)
  obtain ⟨h,loc,good,Q⟩ :=
    the_actual_compact_regular_planar_arcs_admit_one_projection_with_only_finitely_many_nondegenerate_tangent_parameters
      K d₁ d₂ Kc smooth₁ smooth₂ different excluded ec a b ab
  refine ⟨h,loc,good,?_⟩
  intro i P
  have projected (t : ℝ) (located : c i t∈A.chart.source) :
      deriv P t=d₁ i t-h*d₂ i t := by
    have H := rows i t located
    exact ((show HasDerivAt P _ t from HasDerivAt.sub H.1 (HasDerivAt.const_mul h H.2)).deriv).trans
      (congrArg₂ (fun x y : ℝ=>x-h*y) H.1.deriv.symm H.2.deriv.symm)
  refine ⟨(Q i).1.subset ?_,?_⟩
  · intro t ht
    exact ⟨ht.1,(projected t (genuine i t ht.1)).symm.trans ht.2⟩
  · intro t ht critical
    have atOriginal := (projected t (genuine i t ht)).symm.trans critical
    have cC : Continuous (c i) :=
      ((D i).true_real_circle_is_continuous_and_its_actual_set_is_compact (bounds i).1.le (bounds i).2).1
    have near : ∀ᶠ u in 𝓝 t,c i u∈A.chart.source :=
      cC.continuousAt (A.chart.open_source.mem_nhds (genuine i t ht))
    have same : deriv P =ᶠ[𝓝 t] (fun u=>d₁ i u-h*d₂ i u) := near.mono projected
    rw [same.deriv_eq]
    exact ((Q i).2 t ht atOriginal).2

#print axioms the_same_original_contour_is_smooth_and_regular_in_any_receiving_actual_angular_chart
#print axioms the_actual_compact_angular_arcs_in_one_genuine_face_chart_have_only_finitely_many_critical_points_in_one_and_the_same_projection
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

