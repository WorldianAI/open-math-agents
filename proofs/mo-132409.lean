import OMAStatements.S_mo_132409

theorem OMA.solution : type_of% @OMA.S_mo_132409.main := by
  intro a b c
  constructor
  · rintro rfl; exact ⟨min_le_left _ _, min_le_right _ _, (min_choice _ _).imp Eq.symm Eq.symm⟩
  · rintro ⟨h1, h2, rfl | rfl⟩ <;> simp [*]
