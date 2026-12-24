import C30RTod5EveryAlreadySolvedSmallPhysicalExtremeRoofOnOneTrueSharpRoomHasUniformlyVanishingSlopesAndOriginalKillingPairingWithoutChoosingASecondGraph

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- One actual receiving chart remains visible in the output. This is
used when the physical angle must be transported back through that very
chart's differentiated time column, rather than through a separately
chosen chart. -/
theorem c30rTod5_one_finite_actual_extreme_cover_selects_a_single_physical_radius_and_one_receiving_window_for_each_true_sphere_event
    {C Q I:Type*}[TopologicalSpace C][CompactSpace C]
    (sphere:ℝ→Set Q)(ε:I→ℝ)(tick:I→ℕ)(foot:I→Q→C)
    (price:I→Q→C→ℝ→Prop)(buf:ℝ)(bufp:0<buf)
    (mono:∀e q c m M,m≤M→price e q c m→price e q c M)
    (sector:∀a:C,∃(U:Set C)(δ M:ℝ),IsOpen U ∧ a∈U ∧ 0<δ ∧ 1≤M ∧
      ∀r∈Ioo (0:ℝ) δ,∃n:ℕ,∀e:I,n ≤ tick e→ε e=r→∀q∈sphere r,foot e q∈U→price e q a M):
    ∃δ>0,δ≤buf ∧ ∀r∈Ioo (0:ℝ) δ,∃(n:ℕ)(M:ℝ),1≤M ∧
      ∀e:I,n ≤ tick e→ε e=r→∀q∈sphere r,∃a:C,price e q a M:=by
  classical
  choose U δ M opened self δp M1 paid using sector
  obtain ⟨K,cover⟩:=isCompact_univ.elim_finite_subcover U opened (fun a _=>mem_iUnion.mpr ⟨a,self a⟩)
  have hr(S:Finset C):∃r∈Ioo (0:ℝ) buf,∀a∈S,r<δ a:=by
    induction S using Finset.induction_on with
    | empty=>exact ⟨buf/2,⟨half_pos bufp,half_lt_self bufp⟩,by simp⟩
    | @insert a S ha ih=>
      obtain ⟨r,rb,rest⟩:=ih
      refine ⟨min r (δ a/2),⟨lt_min rb.1 (half_pos (δp a)),(min_le_left _ _).trans_lt rb.2⟩,?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with az|hz
      · subst z
        exact (min_le_right _ _).trans_lt (half_lt_self (δp a))
      · exact (min_le_left _ _).trans_lt (rest z hz)
  obtain ⟨d,db,Kd⟩:=hr K
  refine ⟨d,db.1,db.2.le,?_⟩
  intro r rb
  have late(S:Finset C)(Rs:∀i∈S,r<δ i):
      ∃n:ℕ,∃M₀≥1,∀i∈S,∀e:I,n ≤ tick e→ε e=r→∀q∈sphere r,foot e q∈U i→price e q i M₀:=by
    induction S using Finset.induction_on with
    | empty=>exact ⟨0,1,le_rfl,by simp⟩
    | @insert a S ha ih=>
      obtain ⟨n,V,V1,old⟩:=ih (fun i hi=>Rs i (Finset.mem_insert_of_mem hi))
      obtain ⟨n',next⟩:=paid a r ⟨rb.1,Rs a (Finset.mem_insert_self _ _)⟩
      refine ⟨max n n',max V (M a),V1.trans (le_max_left _ _),?_⟩
      intro i hi e hlate he q qr qU
      rcases Finset.mem_insert.mp hi with ia|hi
      · subst i
        exact mono e q a _ _ (le_max_right _ _) (next e ((le_max_right _ _).trans hlate) he q qr qU)
      · exact mono e q i _ _ (le_max_left _ _) (old i hi e ((le_max_left _ _).trans hlate) he q qr qU)
  obtain ⟨n,M₀,M₀p,measure⟩:=late K (fun a ha=>rb.2.trans (Kd a ha))
  refine ⟨n,M₀,M₀p,?_⟩
  intro e he ee q qr
  obtain ⟨a,ha,h⟩:=mem_iUnion₂.mp (cover (mem_univ (foot e q)))
  exact ⟨a,measure a ha e he ee q qr h⟩


/-- Local physical observations are made on the moving alpha foot of each
actual root, not on the stationary label at which the rim was cut. A finite
cover of the original compact angular body selects the radius before any
root, and one later cutoff works on every real point of that same sphere. -/
theorem c30rTod5_one_fixed_extreme_sphere_measures_the_native_lapse_and_temporal_angle_of_every_admitted_late_root_after_its_own_moved_angular_read
    {C Q I:Type*}[TopologicalSpace C][CompactSpace C]
    (sphere:ℝ→Set Q)(ε:I→ℝ)(tick:I→ℕ)(foot:I→Q→C)
    (lapse angle:I→Q→ℝ)(tol buf:ℝ)(tolp:0<tol)(bufp:0<buf)
    (sector:∀a:C,∃(U:Set C)(η M:ℝ),IsOpen U ∧ a∈U ∧ 0<η ∧ 1≤M ∧
      ∀r∈Ioo (0:ℝ) η,∃n:ℕ,∀e:I,n ≤ tick e→ε e=r→∀q∈sphere r,foot e q∈U→
        |lapse e q|<tol ∧ |angle e q|≤M):
    ∃(r:ℝ)(n:ℕ)(M:ℝ),r∈Ioo (0:ℝ) buf ∧ 1≤M ∧
      ∀e:I,n ≤ tick e→ε e=r→∀q∈sphere r,|lapse e q|<tol ∧ |angle e q|≤M:=by
  let paid(e:I)(q:Q)(_a:C)(M:ℝ):Prop:=|lapse e q|<tol ∧ |angle e q|≤M
  obtain ⟨δ,δp,δb,book⟩:=
    c30rTod5_one_finite_actual_extreme_cover_selects_a_single_physical_radius_and_one_receiving_window_for_each_true_sphere_event
      sphere ε tick foot paid buf bufp (fun e q a m M hh h=>⟨h.1,h.2.trans hh⟩) sector
  let r:=δ/2
  have rD:r∈Ioo (0:ℝ) δ:=⟨half_pos δp,half_lt_self δp⟩
  obtain ⟨n,M,Mp,now⟩:=book r rD
  refine ⟨r,n,M,⟨rD.1,rD.2.trans_le δb⟩,Mp,?_⟩
  intro e ne er q qr
  exact (now e ne er q qr).choose_spec


end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_extreme_sphere_measures_the_native_lapse_and_temporal_angle_of_every_admitted_late_root_after_its_own_moved_angular_read
#print axioms EMClassification.Tod4.c30rTod5_one_finite_actual_extreme_cover_selects_a_single_physical_radius_and_one_receiving_window_for_each_true_sphere_event
