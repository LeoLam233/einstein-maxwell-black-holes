import C30RTod5TheSameActualExtremeMetricWordRatesGiveUniformFullTwoDerivativeOperatorsOnItsOwnCompactComparisonWindow
import C30RTod5TheOriginalFourOrdinaryCoordinateWordsThroughOrderTwoPayTheActualFullScalarFrechetDerivativeOperatorOnTheSamePhysicalRoom
namespace EMClassification.Tod4
open Set Filter Function Topology Metric ContinuousLinearMap WedgeEdge
open Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
variable {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y]

private def stationaryWord (D:E→L[ℝ]ℝ×Y) : List Ix4 → (ℝ×Y→ℝ) → ℝ×Y→ℝ
 | [], f => f
 | i::I, f => fun x=>fderiv ℝ (stationaryWord D I f) x (D (eAxis i))

/-- Time-independent coefficients retain their true coordinate words
uniformly over an unbounded time cylinder. The compact family is the
genuine joint parameter and spatial quotient, not a selected time cut. -/
theorem c30rTod5_the_same_stationary_reference_pays_its_coordinate_word_over_every_original_time_at_once
    (π:E→L[ℝ]Y)(P:Set ℝ)(U K:Set Y)(Uo:IsOpen U)(Pc:IsCompact P)(Kc:IsCompact K)(KU:K⊆U)
    (M:ℝ×Y→ℝ)(smooth:∀p∈P,∀y∈U,ContDiffAt ℝ ∞ M (p,y))(I:List Ix4):
    ∃B≥0,∀p∈P,∀z∈π ⁻¹' K,|gncActualOrdinaryWord I (fun w=>M (p,π w)) z|≤B:=by
  let D:E→L[ℝ]ℝ×Y:=(0:E→L[ℝ]ℝ).prod π
  have ref (I:List Ix4) (p:ℝ) (hp:p∈P)(y:Y)(hy:y∈U):
      ContDiffAt ℝ ∞ (stationaryWord D I M) (p,y):=by
    induction I with
    | nil => exact smooth p hp y hy
    | cons i I h =>
      exact (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have d (p:ℝ)(z:E):HasFDerivAt (fun w:E=>(p,π w)) D z:=
    (hasFDerivAt_const (c:=p) z).prodMk π.hasFDerivAt
  have word (I:List Ix4) (p:ℝ)(hp:p∈P)(z:E)(hz:π z∈U):
      gncActualOrdinaryWord I (fun w=>M (p,π w)) z=stationaryWord D I M (p,π z):=by
    induction I generalizing z with
    | nil => rfl
    | cons i I h =>
      have eq:gncActualOrdinaryWord I (fun w=>M (p,π w))=ᶠ[𝓝 z]
          (fun w=>stationaryWord D I M (p,π w)):=
        Filter.Eventually.mono ((Uo.preimage π.continuous).eventually_mem (show z∈π ⁻¹' U from hz))
          (fun w hw=>h w hw)
      have dif:=((ref I p hp (π z) hz).differentiableAt (by simp)).hasFDerivAt.comp z (d p z)
      change fderiv ℝ (gncActualOrdinaryWord I (fun w=>M (p,π w))) z (eAxis i)=_
      rw [eq.fderiv_eq]
      change (fderiv ℝ (stationaryWord D I M ∘ fun w:E=>(p,π w)) z) (eAxis i)=_
      rw [dif.fderiv]
      rfl
  have co:ContinuousOn (stationaryWord D I M) (P×ˢK):=by
    intro x hx
    exact (ref I x.1 hx.1 x.2 (KU hx.2)).continuousAt.continuousWithinAt
  obtain ⟨B,b⟩:=(Pc.prod Kc).bddAbove_image co.abs
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro p hp z hz
  rw [word I p hp z (KU hz)]
  exact (b (mem_image_of_mem _ (show (p,π z)∈P×ˢK from ⟨hp,hz⟩))).trans (le_max_left _ _)

/-- The actual uniformly small ordinary-coordinate remainders of one
joint stationary reference, expressed in the true four basis columns,
supply one full two-jet bound on every physical time line. -/
theorem c30rTod5_the_original_physical_time_cylinder_and_its_same_joint_parameter_reference_pay_one_full_two_jet_bound
    (π:E→L[ℝ]Y)(P:Set ℝ)(U K:Set Y)(Uo:IsOpen U)(Pc:IsCompact P)(Kc:IsCompact K)(KU:K⊆U)
    (M:ℝ×Y→ℝ)(B:ℝ→ℝ→E→ℝ)(η:ℝ)
    (smooth:∀p∈P,∀y∈U,ContDiffAt ℝ ∞ M (p,y))
    (native:∀ε∈Ioo (0:ℝ) η,∀p∈P,∀z∈π ⁻¹' K,ContDiffAt ℝ ∞ (B ε p) z)
    (rate:∀I:List Ix4,∃A≥0,∀ε∈Ioo (0:ℝ) η,∀p∈P,∀z∈π ⁻¹' K,
      |gncActualOrdinaryWord I (B ε p) z-gncActualOrdinaryWord I (fun w=>M (p,π w)) z|≤A*ε):
    ∃C≥0,∀ε∈Ioo (0:ℝ) η,∀p∈P,∀z∈π ⁻¹' K,∀n:ℕ,n≤2→
      ‖iteratedFDeriv ℝ n (B ε p) z‖≤C:=by
  have costs(I:List Ix4):∃C≥0,∀ε∈Ioo (0:ℝ) η,∀p∈P,∀z∈π ⁻¹' K,|gncActualOrdinaryWord I (B ε p) z|≤C:=by
    obtain ⟨C,C0,Cp⟩:=c30rTod5_the_same_stationary_reference_pays_its_coordinate_word_over_every_original_time_at_once
      π P U K Uo Pc Kc KU M smooth I
    obtain ⟨A,A0,Ap⟩:=rate I
    refine ⟨A*(max 0 η)+C,add_nonneg (mul_nonneg A0 (le_max_left _ _)) C0,?_⟩
    intro ε he p hp z hz
    let f:=gncActualOrdinaryWord I (B ε p) z
    let g:=gncActualOrdinaryWord I (fun w=>M (p,π w)) z
    calc
      |f|=|(f-g)+g|:=by rw [sub_add_cancel]
      _≤|f-g|+|g|:=abs_add_le _ _
      _≤_:=add_le_add ((Ap ε he p hp z hz).trans
        (mul_le_mul_of_nonneg_left (he.2.le.trans (le_max_right _ _)) A0)) (Cp p hp z hz)
  obtain ⟨b,b0,bb⟩:=costs []
  choose C C0 cc using fun i:Ix4=>costs [i]
  choose D D0 dd using fun i j:Ix4=>costs [i,j]
  let M₀:=b+∑i:Ix4,C i+∑i:Ix4,∑j:Ix4,D i j
  have pC:0≤∑i:Ix4,C i:=Finset.sum_nonneg (fun i _=>C0 i)
  have pD(i:Ix4):0≤∑j:Ix4,D i j:=Finset.sum_nonneg (fun j _=>D0 i j)
  have pD':0≤∑i:Ix4,∑j:Ix4,D i j:=Finset.sum_nonneg (fun i _=>pD i)
  have M0:0≤M₀:=add_nonneg (add_nonneg b0 pC) pD'
  refine ⟨16*M₀,mul_nonneg (by norm_num) M0,?_⟩
  intro ε he p hp z hz
  refine c30rTod5_actual_ordinary_scalar_coordinate_words_up_to_two_control_every_frechet_operator_at_the_same_event
      (B ε p) z M₀ M0 (native ε he p hp z hz) ((bb ε he p hp z hz).trans
      ((le_add_of_nonneg_right pC).trans (le_add_of_nonneg_right pD'))) ?_ ?_
  · intro i
    apply (cc i ε he p hp z hz).trans
    exact (Finset.single_le_sum (fun k _=>C0 k) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left b0).trans (le_add_of_nonneg_right pD'))
  · intro i j
    apply (dd j i ε he p hp z hz).trans
    exact (Finset.single_le_sum (fun k _=>D0 j k) (Finset.mem_univ i)).trans
      ((Finset.single_le_sum (fun k _=>pD k) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left (add_nonneg b0 pC)))
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_stationary_reference_pays_its_coordinate_word_over_every_original_time_at_once
#print axioms EMClassification.Tod4.c30rTod5_the_original_physical_time_cylinder_and_its_same_joint_parameter_reference_pay_one_full_two_jet_bound
