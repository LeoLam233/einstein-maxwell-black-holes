import TOD4_TOD5_S1_ACTUAL_ROUGH_AMBIENT_NATIVE_CAUSAL_REACH_AND_PUSHUP_R4
import TOD4_S1_ACTUAL_ORIGINAL_STRICT_PIECES_GIVE_PHYSICAL_TURN_TIME_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The same bounded rough physical arc preserves both original
chronological labels between any two interior times. Compactness
is only used on an actual closed parameter interval lying in the
interior; a dummy extension at the two endpoints of the original
arc is not needed. -/
theorem ClassificationInput.actualS1_same_rough_original_arc_interior_times_absorb_ambient_chronology
    (H : ClassificationInput (M:=M) (S:=S)) {Γ : Set M} {b : ℝ→M} {l : ℝ}
    (A : ActualS1SameOriginalRoughCausalArc H Γ b l)
    (s t : ℝ) (S' : s∈Ioo (0:ℝ) l) (T : t∈Ioo (0:ℝ) l) (st : s≤t) :
    AbsorbsStrict (Chronological H.g H.timeDirection) (b s) (b t) := by
  let I := Ioo (0:ℝ) l
  let R (x y : I) := AbsorbsStrict (Chronological H.g H.timeDirection) (b x.val) (b y.val)
  choose r r0 native using (fun x : I=>
    H.actualS1_same_rough_arc_has_actual_local_ambient_causal_reach A x.property)
  let V (x : I) : Set I := Subtype.val ⁻¹' ball x.val (r x)
  have Vo (x : I) : IsOpen (V x) := isOpen_ball.preimage continuous_subtype_val
  have Vi (x : I) : x∈V x := mem_ball_self (r0 x)
  let k : ℝ→ℝ := fun u=>max 0 (min 1 u)
  have kC : Continuous k := continuous_const.max (continuous_const.min continuous_id)
  have kk (u : ℝ) : k u∈Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have km : Monotone k := fun u v h=>max_le_max le_rfl (min_le_min le_rfl h)
  let h : ℝ→ℝ := fun u=>s+k u*(t-s)
  have hin (u : ℝ) : h u∈I := by
    have a := mul_nonneg (kk u).1 (sub_nonneg.mpr st)
    have z := mul_le_mul_of_nonneg_right (kk u).2 (sub_nonneg.mpr st)
    change 0 < s+k u*(t-s) ∧ s+k u*(t-s)<l
    constructor <;> linarith only [a,z,S'.1,T.2]
  let c : ℝ→I := fun u=>⟨h u,hin u⟩
  have cC : Continuous c :=
    (continuous_const.add (kC.mul continuous_const)).subtype_mk _
  have Hh : Monotone h :=
    fun u v E=>add_le_add_right (mul_le_mul_of_nonneg_right (km E) (sub_nonneg.mpr st)) s
  have W : R (c 0) (c 1) := by
    apply actual_interval_local_to_global R (fun _=>AbsorbsStrict.refl _ _) (fun _ _ _ x y=>x.trans y)
      V Vo Vi c cC.continuousOn
    intro x u v _u0 _v1 uv map
    have U : (c u).val∈ball x.val (r x) := map (left_mem_Icc.mpr uv.le)
    have B : (c v).val∈ball x.val (r x) := map (right_mem_Icc.mpr uv.le)
    exact H.actualS1_original_ambient_causal_reach_preserves_chronology
      (native x (c u).val U (c v).val B (Hh uv.le))
  have c0 : (c 0).val=s := by simp [c,h,k]
  have c1 : (c 1).val=t := by simp [c,h,k]
  change AbsorbsStrict (Chronological H.g H.timeDirection) (b (c 0).val) (b (c 1).val) at W
  rwa [c0,c1] at W

/-- The old author's open labels are literally the past/future
chronologies of the same saturated original end, not proxies.
Use only two interior events; existence of such witnesses close
to prescribed open endpoint bands follows by continuity. -/
theorem ClassificationInput.actualS1_same_rough_arc_has_one_physical_turn_in_original_chronology
    (H : ClassificationInput (M:=M) (S:=S)) {Γ : Set M} {b : ℝ→M} {l : ℝ}
    (A : ActualS1SameOriginalRoughCausalArc H Γ b l)
    (s d : ℝ) (S' : s∈Ioo (0:ℝ) l) (D : d∈Ioo (0:ℝ) l) (sd : s<d) :
    let I := saturation H.flow (endTail H.selectedEnd.ι H.R)
    let P := chronoPast H.g H.timeDirection I
    let F := chronoFuture H.g H.timeDirection I
    (∀ x∈Γ,x∈P→x∈F→ActualS1StrictConormalGerm H Γ x) →
    (∀ x∈Γ,x∉P→x∉F→ActualS1StrictConormalGerm H (Γ\(P∪F)) x) →
    b s∈P→b d∈F→
    ∃ t∈Ioo s d,b t∉P ∧ b t∉F ∧ MapsTo b (Ico s t) P ∧ MapsTo b (Ioc t d) F := by
  intro I P F inside corner start finish
  have Po : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨z,Z,X⟩
    have O := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    exact Filter.mem_of_superset (O.mem_nhds X) (fun q Q=>⟨z,Z,Q⟩)
  have Fo : IsOpen F := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨z,Z,X⟩
    have O := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    exact Filter.mem_of_superset (O.mem_nhds X) (fun q Q=>⟨z,Z,Q⟩)
  have all (t : ℝ) (T : t∈Ioo (0:ℝ) l) : b t∈Γ := A.2.2.1 (Ioo_subset_Icc_self T)
  have main : Ioo (0:ℝ) l ⊆ (b ⁻¹' (P∩F))ᶜ := by
    intro u U x
    exact H.actualS1_native_rough_arc_cannot_stay_in_a_strict_original_graph_germ A U
      (inside _ (all u U) x.1 x.2)
      ((show ∀ᶠ t in 𝓝 u,t∈Ioo (0:ℝ) l from isOpen_Ioo.mem_nhds U).mono all)
  let P' := (fun a=>b (s+a))⁻¹' P
  let F' := (fun a=>b (s+a))⁻¹' F
  have Xc : Continuous (fun a=>b (s+a)) := A.2.1.comp (continuous_const.add continuous_id)
  have fill (x : ℝ) (X : x∈Icc (0:ℝ) (d-s)) : s+x∈Ioo (0:ℝ) l :=
    ⟨by linarith only [S'.1,X.1],by linarith only [D.2,X.2]⟩
  have backward (x : ℝ) (X : x∈Icc (0:ℝ) (d-s)) (y : ℝ) (Y : y∈Icc (0:ℝ) (d-s)) (xy : x≤y)
      (Q : y∈P') : x∈P' := by
    obtain ⟨z,Z,h⟩ := Q
    exact ⟨z,Z,(H.actualS1_same_rough_original_arc_interior_times_absorb_ambient_chronology
      A _ _ (fill _ X) (fill _ Y) (add_le_add_right xy s)).2 _ h⟩
  have forward (x : ℝ) (X : x∈Icc (0:ℝ) (d-s)) (y : ℝ) (Y : y∈Icc (0:ℝ) (d-s)) (xy : x≤y)
      (Q : x∈F') : y∈F' := by
    obtain ⟨z,Z,h⟩ := Q
    exact ⟨z,Z,(H.actualS1_same_rough_original_arc_interior_times_absorb_ambient_chronology
      A _ _ (fill _ X) (fill _ Y) (add_le_add_right xy s)).1 _ h⟩
  have room (a b' : ℝ) (a0 : 0≤a) (ab : a<b') (bb : b'≤d-s) :
      ∃ u∈Ioo a b',u∈P'∨u∈F' := by
    by_contra no
    let u := (a+b')/2
    have uI : u∈Ioo a b' := ⟨by dsimp only [u];linarith only [ab],by dsimp only [u];linarith only [ab]⟩
    have atCorner (q : ℝ) (Q : q∈Ioo (s+a) (s+b')) : b q∈Γ\(P∪F) := by
      have Iq : q-s∈Ioo a b' := ⟨by linarith only [Q.1],by linarith only [Q.2]⟩
      have K := fill _ ⟨a0.trans Iq.1.le,Iq.2.le.trans bb⟩
      rw [show s+(q-s)=q by ring] at K
      refine ⟨all q K,fun L=>no ⟨q-s,Iq,?_⟩⟩
      change b (s+(q-s))∈P ∨ b (s+(q-s))∈F
      rwa [show s+(q-s)=q by ring]
    have V : s+u∈Ioo (s+a) (s+b') := ⟨add_lt_add_right uI.1 s,add_lt_add_right uI.2 s⟩
    have G := atCorner _ V
    exact H.actualS1_native_rough_arc_cannot_stay_in_a_strict_original_graph_germ A
      (fill _ ⟨a0.trans uI.1.le,uI.2.le.trans bb⟩)
      (corner _ G.1 (fun h=>G.2 (Or.inl h)) (fun h=>G.2 (Or.inr h)))
      ((show ∀ᶠ q in 𝓝 (s+u),q∈Ioo (s+a) (s+b') from isOpen_Ioo.mem_nhds V).mono atCorner)
  obtain ⟨u,U,up,uf,left,right⟩ := Tod4.actualS1_original_graph_causal_tags_force_one_common_turn_time
    P' F' (Po.preimage Xc) (Fo.preimage Xc) (d-s) (sub_pos.mpr sd)
    (show b (s+0)∈P by rw [add_zero]; exact start)
    (show b (s+(d-s))∈F by rw [show s+(d-s)=d by ring]; exact finish)
    backward forward (fun x X xp xf=>main (fill _ X) ⟨xp,xf⟩) room
  refine ⟨s+u,⟨by linarith only [U.1],by linarith only [U.2]⟩,up,uf,?_,?_⟩
  · intro v V
    have J := left (show v-s∈Ico (0:ℝ) u from ⟨sub_nonneg.mpr V.1,by linarith only [V.2]⟩)
    change b (s+(v-s))∈P at J
    rwa [show s+(v-s)=v by ring] at J
  · intro v V
    have J := right (show v-s∈Ioc u (d-s) from ⟨by linarith only [V.1],sub_le_sub_right V.2 s⟩)
    change b (s+(v-s))∈F at J
    rwa [show s+(v-s)=v by ring] at J

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_rough_original_arc_interior_times_absorb_ambient_chronology
#print axioms EMClassification.ClassificationInput.actualS1_same_rough_arc_has_one_physical_turn_in_original_chronology
