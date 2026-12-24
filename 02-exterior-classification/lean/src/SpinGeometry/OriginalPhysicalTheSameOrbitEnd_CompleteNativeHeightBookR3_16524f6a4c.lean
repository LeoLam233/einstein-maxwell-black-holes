import C30RSeatSpin.OriginalPhysicalTheSameSignedDoubleChartsTransportTheActualOriginalLogDepthWithoutAnIndependentSmoothnessBookR2
import integration_tod3.SpinActualTheConstructedDoubleContainsTheSameOriginalOpenSectionAndItsRealCollarsReachEverySeamPoint
import integration_tod3.SpinActualGrowingRimPhysicalLimit

/-! The measured Dirac argument's height is produced from the actual
unbounded log ends of the one filled original cut and the exact chart
identification in the two open sheets. This theorem leaves no
independently stipulated smooth height, compact remainder on the
double, copy end grouping, signed side, or reflected end depth. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford SpinEnd
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

universe u v w a
variable {X : Type u} {Q : Type v} {I : Type w} {Y : I→Type a}
  [TopologicalSpace X] [TopologicalSpace Q] [Fintype I]
  [∀i,TopologicalSpace (Y i)] [∀i,CompactSpace (Y i)]
  {b : X→ℝ}
local notation "B" => ActualSpinCompactHeightDouble b
local notation "U" => actualSpinGenuineOriginalOpenHalfOfConstructedDouble b
local notation "Uo" => actual_spin_the_true_signed_height_makes_the_genuine_positive_sheet_open b

theorem actual_spin_the_same_unbounded_orbit_collars_and_literal_signed_charts_supply_the_whole_native_radial_height
    (bc : Continuous b) (bn : ∀x,0≤b x) [Nonempty U]
    (e₀ : (b ⁻¹' Ioi (0:ℝ) : Set X)≃ₜ Q)
    (A : ActualSpatialMetricAtlas B) (P : ActualSpatialMetricAtlas Q)
    (C : ∀i,ActualTopologicalProductCollar Q (Y i)) (d : I→ℝ)
    (lower : ∀ i,(C i).lower<d i) (dp : ∀i,0≤d i)
    (ε : I→ℝ) (εp : ∀i,0<ε i)
    (away : ∀i,∀x∈((C i).U:Set Q),ε i≤b (e₀.symm x).val)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U:Set Q) ((C j).U:Set Q))) :
    let e : U≃ₜ Q := (actualSpinTrueOpenHalfIdentifiesExactlyTheOriginalOpenSection b bc bn).trans e₀
    let ρ := actualSpinTrueCompactHeightDoubleReflection b
    let Cx := fun i=>actualSpinOldOrbitCollarOnTheSameFilledOpenHalf bc e₀ (C i) (ε i) (εp i) (away i)
    let far (i : I) (x : X) (hx : x∈(Cx i).U) : 0<b x :=
      (((actual_spin_the_filled_half_keeps_the_actual_quotient_chart_both_depth_and_angle
        bc e₀ (C i) (ε i) (εp i) (away i)).1 x).mp hx).choose
    let G := fun k : Bool×I=>actualSpinTheOriginalUnboundedEndOnItsSignedGraph bc bn (Cx k.2) (far k.2) k.1
    letI : ChartedSpace SpaceModel B := A.actualSamePhysicalChartedSpace
    letI : ChartedSpace SpaceModel Q := P.actualSamePhysicalChartedSpace
    IsCompact (originalDistinctAngularEndCut Cx d (Finset.univ : Finset I)) →
    IsManifold CutModel ∞ B → IsManifold CutModel ∞ Q →
    (∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e P p) →
    (∀p : U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans
      (actualSpinOriginalChartInThePositiveHalf U Uo e P p)) →
    (∀i,ContMDiffOn CutModel RModel ∞ (actualSpinRawOriginalCollarClock (C i)) (C i).U) →
    ∃ D : ActualSpinEndHeightCover B (Bool×I),
      (∀k,D.tail k=(actualSpinTrueOpenTailAbovePhysicalHeight (G k) (d k.2) : Set B)) ∧
      (∀k,D.depth k=actualSpinNativeSmoothCutHeightProfile (d k.2) ∘ actualSpinRawOriginalCollarClock (G k)) ∧
      (∀x,D.height (ρ x)=D.height x) ∧
      (∀k, (∀ᶠ x in D.markedEndFilter k,x∈U) ∨ (∀ᶠ x in D.markedEndFilter k,x∉U)) ∧
      ∀k x (hx : x∈(G k).U),d k.2+2<((G k).coordinates ⟨x,hx⟩).2.val →
        (D.depth k =ᶠ[𝓝 x] actualSpinRawOriginalCollarClock (G k)) ∧
          (D.height =ᶠ[𝓝 x] actualSpinRawOriginalCollarClock (G k)) := by
  classical
  intro e ρ Cx far G
  letI : ChartedSpace SpaceModel B := A.actualSamePhysicalChartedSpace
  letI : ChartedSpace SpaceModel Q := P.actualSamePhysicalChartedSpace
  intro Kx HM HQ hp hn raw
  letI : IsManifold CutModel ∞ B := HM
  letI : IsManifold CutModel ∞ Q := HQ
  let proj := actualSpinProjectCompactHeightDouble b
  have xRead (i : I) :=
    actual_spin_the_filled_half_keeps_the_actual_quotient_chart_both_depth_and_angle
      bc e₀ (C i) (ε i) (εp i) (away i)
  have sepX : Pairwise (fun i j=>Disjoint ((Cx i).U:Set X) ((Cx j).U:Set X)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x hi hj
    obtain ⟨pos,ho⟩:=((xRead i).1 x).mp hi
    obtain ⟨_,ht⟩:=((xRead j).1 x).mp hj
    exact Set.disjoint_left.mp (sep ne) ho ht
  have double := actual_spin_the_real_untruncated_double_has_its_labelled_unbounded_physical_ends_and_exact_same_true_compact_complement
      bc bn Cx far sepX
  have Kb : IsCompact (originalDistinctAngularEndCut G (fun k=>d k.2) (Finset.univ : Finset (Bool×I))) := by
    have h := (double.2.2 d (Finset.univ : Finset I)).2 Kx
    have all : (Finset.univ : Finset Bool).product (Finset.univ : Finset I) =
        (Finset.univ : Finset (Bool×I)) := by
      apply Finset.ext
      intro k
      exact ⟨fun _=>Finset.mem_univ _,fun _=>Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩⟩
    rw [all] at h
    exact h
  have smoothG (k : Bool×I) :
      ContMDiffOn CutModel RModel ∞ (actualSpinRawOriginalCollarClock (G k)) (G k).U := by
    obtain ⟨s,i⟩:=k
    let r : B≃ₜ B := if s then ρ else Homeomorph.refl B
    have mark (p : U) : A.chart (r.symm p.val)=r.toOpenPartialHomeomorph.trans
        (actualSpinOriginalChartInThePositiveHalf U Uo e P p) := by
      cases s
      · simpa [r] using hp p
      · exact hn p
    have inside (x : B) (hx : x∈(G (s,i)).U) : r x∈U ∧ proj x∈(Cx i).U := by
      cases s <;> exact hx
    have original (x : B) (hx : x∈(G (s,i)).U) : ∃ u : r x∈U,e ⟨r x,u⟩∈(C i).U := by
      obtain ⟨bx,inX⟩:=inside x hx
      obtain ⟨_,inQ⟩:=((xRead i).1 (proj x)).mp inX
      exact ⟨bx,by cases s <;> exact inQ⟩
    have rows (x : B) (hx : x∈(G (s,i)).U) :
        actualSpinRawOriginalCollarClock (G (s,i)) x=
          (actualSpinOriginalScalarOnItsGenuineOpenSheet U e (actualSpinRawOriginalCollarClock (C i)) ∘ r) x := by
      obtain ⟨u,inQ⟩:=original x hx
      have inX := (inside x hx).2
      have bp := far i (proj x) inX
      have eRead : e ⟨r x,u⟩=e₀ ⟨proj x,bp⟩ := by cases s <;> rfl
      have qSource : e₀ ⟨proj x,bp⟩∈(C i).U := eRead ▸ inQ
      have c := (xRead i).2 (proj x) inX bp qSource
      change actualSpinRawOriginalCollarClock (G (s,i)) x=
        actualSpinOriginalScalarOnItsGenuineOpenSheet U e (actualSpinRawOriginalCollarClock (C i)) (r x)
      rw [actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ hx,
        actual_spin_the_two_lifted_physical_end_charts_read_the_same_original_radius_and_angle]
      change ((Cx i).coordinates ⟨proj x,inX⟩).2.val=
        actualSpinOriginalScalarOnItsGenuineOpenSheet U e (actualSpinRawOriginalCollarClock (C i)) (r x)
      rw [c,actualSpinOriginalScalarOnItsGenuineOpenSheet,dite_eq_left u,eRead,
        actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ qSource]
    have reg := actual_spin_the_original_scalar_depth_is_smooth_in_each_unchanged_signed_sheet_chart
      A P U Uo e r mark (actualSpinRawOriginalCollarClock (C i)) (C i).U (C i).U.isOpen HM HQ (raw i)
    exact (reg.mono (fun x hx=>original x hx)).congr rows
  let swap : (Bool×I)≃(Bool×I) := {
    toFun:=fun k=>(!k.1,k.2), invFun:=fun k=>(!k.1,k.2)
    left_inv:=by rintro ⟨s,i⟩;cases s <;> rfl
    right_inv:=by rintro ⟨s,i⟩;cases s <;> rfl }
  let cut : Bool×I→ℝ := fun k=>d k.2
  have bound (k : Bool×I) : (G k).lower<cut k := lower k.2
  let D := actualSpinTheSameHeterogeneousOriginalCutHeightCover G cut bound (fun k=>dp k.2) double.1 smoothG Kb
  have θ (k : Bool×I) (x : B) := double.2.1 k x
  refine ⟨D,fun _=>rfl,fun _=>rfl,?_,?_,?_⟩
  · exact actual_spin_the_same_heterogeneous_original_cut_height_is_even_under_its_true_end_exchange
      G cut bound (fun k=>dp k.2) double.1 smoothG Kb ρ swap (fun _=>rfl)
        (fun k x=>(θ k x).1) (fun k x _=>(θ k x).2)
  · rintro ⟨s,i⟩
    have loc (x : B) (hx : x∈D.tail (s,i)) : x∈(G (s,i)).U :=
      ((actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate
        (G (s,i)) (d i) x).mp hx).choose
    cases s
    · exact Or.inl ((D.eventually_on_same_marked_end (false,i) _).2
        ⟨0,fun x hx _=>(loc x hx).1⟩)
    · exact Or.inr ((D.eventually_on_same_marked_end (true,i) _).2
        ⟨0,fun x hx _ u=>by
          have poss : 0<actualSpinSignedCompactHeightDouble b x := u
          have neg : 0< -(actualSpinSignedCompactHeightDouble b x) := (loc x hx).1
          exact (not_lt_of_ge poss.le) (neg_pos.mp neg)⟩)
  · intro k x hx deep
    exact actual_spin_the_deep_heterogeneous_end_has_the_original_log_depth_as_a_germ_in_both_consumers
      G cut bound (fun j=>dp j.2) double.1 smoothG Kb k x hx deep

#print axioms actual_spin_the_same_unbounded_orbit_collars_and_literal_signed_charts_supply_the_whole_native_radial_height
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
