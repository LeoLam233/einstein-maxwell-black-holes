import C30RTod6OnTheTruePositiveAnnularRoomTheSameCompactJetAndLocalWeakEquationSufficeForFirstHolderBoundsOfTheOriginalGraphItselfWithoutAGlobalExtensionAssumption

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "M4" => Matrix Ix4 Ix4 ℝ

abbrev Tod5PhysicalMatrixAndGraphSlope := M4 × V

def c30rTod5OwnMatrixConormalPressure (a:Tod5PhysicalMatrixAndGraphSlope):ℝ :=
  stationaryGraphPressure (fun _=>a.1) (fun _ i=>a.2 i) 0

def c30rTod5OwnMatrixConormalCurrent (i:Ix4)(a:Tod5PhysicalMatrixAndGraphSlope):ℝ :=
  actualGraphVerticalFrozenJetFlux (fun _=>a.1) i (0,0,a.2)

def c30rTod5PhysicalSlopeCurrentRoom : Set Tod5PhysicalMatrixAndGraphSlope:=
  {a|a.1.det<0 ∧ 0<c30rTod5OwnMatrixConormalPressure a}

/-- The full physical current depends on its sixteen actual matrix entries
and the three displayed slopes, with no dependence on a scale parameter.
Its derivatives are ordinary smooth operations on the genuine negative
determinant and positive conormal-pressure room. -/
theorem c30rTod5_the_same_actual_matrix_slope_current_is_jointly_smooth_on_its_full_physical_pressure_room :
  IsOpen c30rTod5PhysicalSlopeCurrentRoom ∧
  (∀i:Ix4,ContDiffOn ℝ ∞ (c30rTod5OwnMatrixConormalCurrent i) c30rTod5PhysicalSlopeCurrentRoom):=by
  let T:=Tod5PhysicalMatrixAndGraphSlope
  let D:Set T:={x|x.1.det<0}
  let P:=c30rTod5OwnMatrixConormalPressure
  let G:T→M4:=Prod.fst
  let Q:T→M4:=fun a=>(G a)⁻¹
  let p (i:Ix3)(a:T):ℝ:=a.2 i
  let pr₁ (i:Ix4):M4→L[ℝ](Ix4→ℝ):=ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>Ix4→ℝ) i
  let pr₂ (j:Ix4):(Ix4→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>ℝ) j
  let proj(i j:Ix4):M4→L[ℝ]ℝ:=(pr₂ j).comp (pr₁ i)
  have g(i j:Ix4):ContDiff ℝ ∞ (fun a:T=>G a i j):=
    (proj i j).contDiff.comp contDiff_fst
  have d:ContDiff ℝ ∞ (fun a:T=>(G a).det):=by
    apply contDiffOn_univ.mp
    exact actualMatrix_det_contDiffOn _ G (fun i j=>(g i j).contDiffOn)
  have od:IsOpen D:=isOpen_lt d.continuous continuous_const
  have nz(a:T)(ha:a∈D):(G a).det≠0:=(show (G a).det<0 from ha).ne
  have q(i j:Ix4):ContDiffOn ℝ ∞ (fun a:T=>Q a i j) D:=
    actualMatrix_inverse_coefficient_contDiffOn _ G (fun i j=>(g i j).contDiffOn) nz i j
  have ps(i:Ix3):ContDiff ℝ ∞ (p i):=
    (show V→L[ℝ]ℝ from PiLp.proj 2 (fun _:Ix3=>ℝ) i).contDiff.comp contDiff_snd
  have part(i:Ix4):ContDiffOn ℝ ∞ (fun a:T=>∑j:Ix3,Q a i j.succ*p j a) D:=
    ContDiffOn.sum (fun j _=>(q i j.succ).mul (ps j).contDiffOn)
  have sqs:ContDiffOn ℝ ∞ (fun a:T=>∑i:Ix3,∑j:Ix3,Q a i.succ j.succ*p i a*p j a) D:=
    ContDiffOn.sum (fun i _=>ContDiffOn.sum (fun j _=>
      ((q i.succ j.succ).mul (ps i).contDiffOn).mul (ps j).contDiffOn))
  have pres:ContDiffOn ℝ ∞ P D:=
    ((contDiffOn_const.sub (q 0 0)).add (contDiffOn_const.mul (part 0))).sub sqs
  have o:IsOpen c30rTod5PhysicalSlopeCurrentRoom:=by
    rw [_root_.isOpen_iff_mem_nhds]
    intro a ha
    have hD:a∈D:=ha.1
    have pa:ContinuousAt P a:=pres.continuousOn.continuousAt (od.mem_nhds hD)
    have ph:{b:T|0<P b}∈𝓝 a:=pa (Ioi_mem_nhds ha.2)
    filter_upwards [od.eventually_mem hD,ph] with b h₁ h₂
    exact ⟨h₁,h₂⟩
  have sub:c30rTod5PhysicalSlopeCurrentRoom⊆D:=fun _ h=>h.1
  have r:ContDiffOn ℝ ∞ (fun a:T=>Real.sqrt (P a)) c30rTod5PhysicalSlopeCurrentRoom:=
    (pres.mono sub).sqrt (fun a ha=>ha.2.ne')
  have v:ContDiffOn ℝ ∞ (fun a:T=>Real.sqrt (-(G a).det)) c30rTod5PhysicalSlopeCurrentRoom:=
    d.contDiffOn.neg.sqrt (fun a ha=>neg_ne_zero.mpr ha.1.ne)
  refine ⟨o,fun i=>?_⟩
  apply (v.mul ((((part i).sub (q i 0)).mono sub).div r (fun a ha=>Real.sqrt_ne_zero'.mpr ha.2))).congr
  intro a ha
  change Real.sqrt |(G a).det| * (((∑j:Ix3,Q a i j.succ*p j a)-Q a i 0)/Real.sqrt (P a)) =
    Real.sqrt (-(G a).det)*(((∑j:Ix3,Q a i j.succ*p j a)-Q a i 0)/Real.sqrt (P a))
  rw [abs_of_neg ha.1]

/-- For a true compact chamber the current and its first two operator
derivatives have a uniform price, even for an arbitrary indexing of the
physical charts (in particular, for scales tending to a missing value). -/
theorem c30rTod5_the_true_universal_physical_current_owns_one_two_jet_price_on_each_compact_matrix_conormal_chamber
    (K:Set Tod5PhysicalMatrixAndGraphSlope)(Kc:IsCompact K)(KU:K⊆c30rTod5PhysicalSlopeCurrentRoom):
    ∃B≥0,∀i:Ix4,∀n:ℕ,n≤2→∀a∈K,‖iteratedFDeriv ℝ n (c30rTod5OwnMatrixConormalCurrent i) a‖≤B:=by
  obtain ⟨o,s⟩:=c30rTod5_the_same_actual_matrix_slope_current_is_jointly_smooth_on_its_full_physical_pressure_room
  have each(i:Ix4)(n:Fin 3):∃c≥0,∀a∈K,
      ‖iteratedFDeriv ℝ n.val (c30rTod5OwnMatrixConormalCurrent i) a‖≤c:=by
    by_cases ne:K.Nonempty
    · have h:ContinuousOn
          (fun a=>‖iteratedFDeriv ℝ n.val (c30rTod5OwnMatrixConormalCurrent i) a‖) K:=
        (ContinuousOn.continuousOn_iteratedFDeriv (s i) o (show (n.val:ℕ∞ω)≤∞ by simp)).norm.mono KU
      obtain ⟨x,xK,big⟩:=Kc.exists_isMaxOn ne h
      exact ⟨_,norm_nonneg _,fun a ha=>big ha⟩
    · exact ⟨0,le_rfl,fun a ha=>(ne ⟨a,ha⟩).elim⟩
  choose c c0 cc using each
  let B:=∑i:Ix4,∑n:Fin 3,c i n
  refine ⟨B,Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun n _=>c0 i n)),?_⟩
  intro i n hn x xK
  let a:Fin 3:=⟨n,by omega⟩
  exact (cc i a x xK).trans ((Finset.single_le_sum (fun j _=>c0 i j) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (fun j _=>Finset.sum_nonneg (fun k _=>c0 j k)) (Finset.mem_univ i)))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_matrix_slope_current_is_jointly_smooth_on_its_full_physical_pressure_room
#print axioms EMClassification.Tod4.c30rTod5_the_true_universal_physical_current_owns_one_two_jet_price_on_each_compact_matrix_conormal_chamber
