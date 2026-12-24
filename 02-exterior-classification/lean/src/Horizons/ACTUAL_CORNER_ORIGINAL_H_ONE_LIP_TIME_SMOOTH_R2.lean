import TOD6_HORIZON_ACTUAL_CORNER_TWO_HEIGHTS_SMOOTH_JETS_SAME_OPEN_SIDE
import TOD6_HORIZON_ACTUAL_CORNER_SAME_LIP_AND_TIME_SMOOTH_AT_CENTER_R2
import TOD6_HORIZON_ACTUAL_CORNER_VERTICAL_ACTUAL_AXIS_DERIVATIVE

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- From original H alone, the selected real corner lip and its
chronological boundary time are smooth at the common original point.
No smooth representative is substituted for either original height. -/
theorem ClassificationInput.original_corner_one_actual_lip_and_time_smooth
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (hPlus : p ∈ H.HplusClosed) (hMinus : p ∈ H.HminusClosed) (hCl : p ∈ closure H.outside) :
    ∃ L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel, ∃ R > (0:ℝ), ∃ d > (0:ℝ),
      ∃ P Q : SpaceModel → ℝ, P 0 = 0 ∧ Q 0 = 0 ∧
      MapsTo (fun x => extChartAt STModel p p+L x) (Ioo (-d) d ×ˢ ball (0:SpaceModel) R)
        (extChartAt STModel p).target ∧
      (∀ x ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R,
        let z := (extChartAt STModel p).symm (extChartAt STModel p p+L x)
        (z ∈ H.outside ↔ Q x.2 < x.1 ∧ x.1 < P x.2) ∧
        (z ∈ H.HplusClosed ↔ x.1 = P x.2) ∧ (z ∈ H.HminusClosed ↔ x.1 = Q x.2)) ∧
      ∃ axis : SpaceModel, ‖axis‖ = 1 ∧ ∃ v > (0:ℝ), ∃ top > (0:ℝ),
      ∃ a : SpaceModel → ℝ, a 0 = 0 ∧
        ContDiffAt ℝ ∞ a 0 ∧ ContDiffAt ℝ ∞ (fun y => P (a y • axis+y)) 0 ∧
        (∀ y ∈ closedBall (0:SpaceModel) v, a y ∈ Ioo (-top) top ∧ (P-Q) (a y • axis+y) = 0 ∧
          ∀ t ∈ Ioo (-top) top,
            (0 < (P-Q) (t • axis+y) ∧ 0 < fderiv ℝ (P-Q) (t • axis+y) axis) ↔ a y < t) := by
  obtain ⟨L,R,hR,d,hd,Kp,Kq,K,P,Q,J,hJ,hP,hQ,hP₀,hQ₀,hChart,hJLaw,hRead,
    axis,hN,v,hv,top,hTop,C,κ,hκ,a,ha,hLip,hSide,hALip⟩ :=
    H.actual_original_corner_one_true_exterior_side_lip_with_Hessian_law hPlus hMinus hCl
  let A := originalCornerVerticalAffine axis
  let f := P ∘ A
  let g := Q ∘ A
  let u := fun y : SpaceModel => P (a y • axis+y)
  let K₀ : NNReal := ⟨max C 0,le_max_right _ _⟩
  have hAL : ∀ y ∈ closedBall (0:SpaceModel) v, ∀ w ∈ closedBall (0:SpaceModel) v,
      |a y-a w| ≤ (K₀:ℝ)*‖y-w‖ :=
    fun y hy w hw => (hALip y hy w hw).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hL : LipschitzOnWith K₀ a (closedBall 0 v) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro y hy w hw
    simpa only [dist_eq_norm,Real.norm_eq_abs] using hAL y hy w hw
  have hDom (y : SpaceModel) (hy : y ∈ closedBall (0:SpaceModel) v)
      (t : ℝ) (ht : t ∈ Ioo (-top) top) (hta : a y < t) :
      t • axis+y ∈ ball (0:SpaceModel) R ∧ 0 < (P-Q) (t • axis+y) :=
    ⟨(hSide y hy t ht hta).1,(((hLip y hy).2.2 t ht).mpr hta).1⟩
  have hFull (x : SpaceModel) (hx : x ∈ ball (0:SpaceModel) R) (hx0 : 0 < (P-Q) x)
      (b : SpaceModel → ℝ) (hb : b ∈ ({P,Q}:Set (SpaceModel → ℝ))) :
      ContDiffAt ℝ (1+1) b x ∧ ‖fderiv ℝ (fderiv ℝ b) x‖ ≤ K ∧
        fderiv ℝ (fderiv ℝ b) x = J (x,b x,fderiv ℝ b x) := by
    obtain ⟨hpc,hqc,hpb,hqb,hj⟩ := hJLaw x hx hx0
    rcases (show b=P ∨ b=Q from by simpa only [mem_insert_iff,mem_singleton_iff] using hb) with hbP|hbQ
    · rw [hbP]; exact ⟨hpc.of_le (by simp),hpb,hj P (by simp)⟩
    · rw [hbQ]; exact ⟨hqc.of_le (by simp),hqb,hj Q (by simp)⟩
  obtain ⟨O,hO,hO₀,pj,qj,hPJ,hQJ,hReadJ⟩ :=
    horizon_corner_two_actual_height_jets_smooth_same_open_side axis a v top R K₀ hv hTop K₀.property ha
      hAL P Q Kp Kq K hP hQ hP₀ hQ₀ (fun y hy => (hLip y hy).1) hDom J hJ hFull
  obtain ⟨B,hB,hBC⟩ := original_corner_true_vertical_extension_rhs axis J hJ
  have hTr (y : SpaceModel) (hy : y ∈ closedBall (0:SpaceModel) v) :
      a y < top ∧ f (y,a y) = u y ∧ g (y,a y) = u y := by
    have he : P (a y • axis+y) = Q (a y • axis+y) := sub_eq_zero.mp (hLip y hy).2.1
    have hA : A (y,a y) = a y • axis+y := original_corner_vertical_affine_reads_actual_point axis y (a y)
    exact ⟨(hLip y hy).1.2,by change P (A (y,a y)) = u y; rw [hA],
      by change Q (A (y,a y)) = u y; rw [hA]; exact he.symm⟩
  have hSm : ContDiffAt ℝ ∞ a 0 ∧ ContDiffAt ℝ ∞ u 0 := by
    refine horizon_corner_actual_same_lip_and_time_smooth_at_center a u v top hv hTop ha K₀ hL
      O hO hO₀ pj qj hPJ hQJ f g (hP.continuous.comp A.continuous) (hQ.continuous.comp A.continuous)
      hTr B B hB.continuous hB.continuous κ hκ ?_
    intro x hx
    obtain ⟨hxS,hxLo,hxHi⟩ := (show x.1 ∈ closedBall (0:SpaceModel) v ∧ a x.1 < x.2 ∧ x.2 < top from hx.2)
    have hXt : x.2 ∈ Ioo (-top) top := ⟨(hLip x.1 hxS).1.1.trans hxLo,hxHi⟩
    obtain ⟨hxR,hxG⟩ := hDom x.1 hxS x.2 hXt hxLo
    have hAx : A x = x.2 • axis+x.1 := original_corner_vertical_affine_reads_actual_point axis x.1 x.2
    have hpR := hFull (A x) (hAx.symm ▸ hxR) (hAx.symm ▸ hxG) P (by simp)
    have hqR := hFull (A x) (hAx.symm ▸ hxR) (hAx.symm ▸ hxG) Q (by simp)
    have dp : ContDiffAt ℝ (1+1) f x := hpR.1.comp x A.contDiff.contDiffAt
    have dq : ContDiffAt ℝ (1+1) g x := hqR.1.comp x A.contDiff.contDiffAt
    have hP' : DifferentiableAt ℝ P (A x) := hpR.1.differentiableAt (by simp)
    have hQ' : DifferentiableAt ℝ Q (A x) := hqR.1.differentiableAt (by simp)
    refine ⟨(hReadJ x hx).1,(hReadJ x hx).2,
      ⟨dp.differentiableAt (by simp),dp.fderiv_right_succ.differentiableAt (by simp)⟩,
      ⟨dq.differentiableAt (by simp),dq.fderiv_right_succ.differentiableAt (by simp)⟩,
      hBC P x hpR.1 hpR.2.2,hBC Q x hqR.1 hqR.2.2,?_⟩
    change κ ≤ fderiv ℝ (P ∘ A) x (0,1)-fderiv ℝ (Q ∘ A) x (0,1)
    rw [original_corner_vertical_actual_axis_derivative axis P x hP',
      original_corner_vertical_actual_axis_derivative axis Q x hQ']
    have hD : fderiv ℝ (P-Q) (A x) = fderiv ℝ P (A x)-fderiv ℝ Q (A x) :=
      (hP'.hasFDerivAt.sub hQ'.hasFDerivAt).fderiv
    rw [←sub_apply,←hD,hAx]
    exact (hSide x.1 hxS x.2 hXt hxLo).2
  exact ⟨L,R,hR,d,hd,P,Q,hP₀,hQ₀,hChart,hRead,axis,hN,v,hv,top,hTop,a,ha,hSm.1,hSm.2,hLip⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_corner_one_actual_lip_and_time_smooth
