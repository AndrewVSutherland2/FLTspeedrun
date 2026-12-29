import Mathlib.Data.Nat.Basic
def d : String := r#"
	 		  			   				    	 	 	
	 		  			   				    	 	 	
"#
theorem foo : (d.toList.filter (· == '\t')).length = 26 := by decide +kernel
